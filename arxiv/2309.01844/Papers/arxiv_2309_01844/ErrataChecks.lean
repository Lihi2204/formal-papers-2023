module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Layth Al-Hellawi, Rachael Alvir, Barbara F.
   Csima, Xinyue Xie, "Effectiveness of Walker's Cancellation Theorem", arXiv:2309.01844,
   https://arxiv.org/abs/2309.01844. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01844.CyclicCancellation
public import Papers.arxiv_2309_01844.DeveauUniform
public import Papers.arxiv_2309_01844.NumberedGroups
public import Papers.arxiv_2309_01844.WalkerAlgebra
import PaperLib.Computability.EffectiveAlgebra.Basic
import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Formalization Notes Counterexamples and Joint Non-Vacuity Witnesses

Machine-checked counterexamples for the compiled errata in `Draft2.tex` beyond Lemma 2.2 (already
refuted on $\mathbb{Z}_2 \times \mathbb{Z}$ in `WalkerAlgebra.lean`), together with a computable
numbering of the mixed infinite abelian group $\mathbb{Z}_2 \times \mathbb{Z}$ verifying that the
hypotheses and conclusions of `cyclic_walker_cancellation` and `deveau_uniform_finite_cancellation`
are jointly satisfied on a nontrivial finite-summand instance.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2309_01844.errataA`, `Papers.arxiv_2309_01844.errataB`,
  `Papers.arxiv_2309_01844.errataG`, `Papers.arxiv_2309_01844.errataH`,
  `Papers.arxiv_2309_01844.lemma_2_3_case2_zero_counterexample`: counterexample on
  $\mathbb{Z} \times \mathbb{Z}$ refuting the Lemma 2.3 Case 2 generator criterion at $u = 0$
  when $G / D \cong \mathbb{Z}$.
- `Papers.arxiv_2309_01844.lemma_2_4_nat_search_counterexample`: counterexample on
  $\mathbb{Z} \times \mathbb{Z}$ refuting the $\omega$-search in the proof of Lemma 2.4 at
  $g_0 = -u_0$.
- `Papers.arxiv_2309_01844.νMix`, `Papers.arxiv_2309_01844.νMix_apply`,
  `Papers.arxiv_2309_01844.νMix_symm_apply`,
  `Papers.arxiv_2309_01844.exists_nonvacuous_cyclic_and_deveau_witness`: computable bijection
  $\mathbb{N} \simeq \mathbb{Z}_2 \times \mathbb{Z}$ and joint non-vacuity witness instantiating
  both `cyclic_walker_cancellation` and `deveau_uniform_finite_cancellation`.

## Source correspondence

- Deveau's uniform finite cancellation (Theorem 1.2 Part 2) and cyclic cancellation
  (Theorem 2.1): `Draft2.tex`, lines 108–120 and 185–187
  (`arXiv:2309.01844`).
- Lemma 2.3 Case 2 (`Draft2.tex`, lines 265–272) and Lemma 2.4 proof (`Draft2.tex`,
  lines 283–289).

## Formalization Notes

- Lemma 2.3 Case 2 (`Draft2.tex`, lines 267–272) checks $u \in (G - H) \cup \{0\}$ via
  $\exists \tilde{u} \in G - H,\, \exists n > 1,\, (u - n \cdot \tilde{u}) \in D$, which is
  false at $u = 0$ when $G / D \cong \mathbb{Z}$ (`lemma_2_3_case2_zero_counterexample`).
- Lemma 2.4 (`Draft2.tex`, line 288) searches $k \in \omega$ for $(g - k u) \in D$, missing
  negative multiples such as $g_0 = -u_0$ (`lemma_2_4_nat_search_counterexample`).
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable

/-! ### Errata 1 and 2: Counterexamples on $\mathbb{Z} \times \mathbb{Z}$ -/

/-- First infinite cyclic summand $\mathbb{Z} \times \{0\} \le \mathbb{Z} \times \mathbb{Z}$
for the Lemma 2.3 Case 2 counterexample. -/
def errataA : AddSubgroup (ℤ × ℤ) :=
  AddSubgroup.zmultiples ((1 : ℤ), (0 : ℤ))

/-- Definitional unfolding of `errataA`. -/
theorem errataA_def : errataA = AddSubgroup.zmultiples ((1 : ℤ), (0 : ℤ)) := by rfl

/-- Second infinite cyclic summand $\mathbb{Z} \times \{0\} \le \mathbb{Z} \times \mathbb{Z}$
for the Lemma 2.3 Case 2 counterexample. -/
def errataB : AddSubgroup (ℤ × ℤ) := errataA

/-- Definitional unfolding of `errataB`. -/
theorem errataB_def : errataB = errataA := by rfl

/-- Infinite cyclic complement $\{0\} \times \mathbb{Z}$ of `errataA`. -/
def errataG : AddSubgroup (ℤ × ℤ) :=
  AddSubgroup.zmultiples ((0 : ℤ), (1 : ℤ))

/-- Definitional unfolding of `errataG`. -/
theorem errataG_def : errataG = AddSubgroup.zmultiples ((0 : ℤ), (1 : ℤ)) := by rfl

/-- Diagonal infinite cyclic complement $\langle (1, 1) \rangle$ of `errataB`. -/
def errataH : AddSubgroup (ℤ × ℤ) :=
  AddSubgroup.zmultiples ((1 : ℤ), (1 : ℤ))

/-- Definitional unfolding of `errataH`. -/
theorem errataH_def : errataH = AddSubgroup.zmultiples ((1 : ℤ), (1 : ℤ)) := by rfl

private theorem mem_errataA_iff (x : ℤ × ℤ) : x ∈ errataA ↔ x.2 = 0 := by
  rw [errataA_def, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨_, hk⟩ ↦ by simpa using congrArg Prod.snd hk.symm,
    fun hx2 ↦ ⟨x.1, Prod.ext (by simp) (by simp [hx2])⟩⟩

private theorem mem_errataG_iff (x : ℤ × ℤ) : x ∈ errataG ↔ x.1 = 0 := by
  rw [errataG_def, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨_, hk⟩ ↦ by simpa using congrArg Prod.fst hk.symm,
    fun hx1 ↦ ⟨x.2, Prod.ext (by simp [hx1]) (by simp)⟩⟩

private theorem mem_errataH_iff (x : ℤ × ℤ) : x ∈ errataH ↔ x.1 = x.2 := by
  rw [errataH_def, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ⟨x.2, Prod.ext (by simpa using hx.symm) (by simp)⟩⟩
  have h1 : k = x.1 := by simpa using congrArg Prod.fst hk
  have h2 : k = x.2 := by simpa using congrArg Prod.snd hk
  exact h1.symm.trans h2

private theorem errataG_inf_errataH_eq_bot : errataG ⊓ errataH = ⊥ := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  have h1 := (mem_errataG_iff x).mp hx.1
  have h2 := (mem_errataH_iff x).mp hx.2
  exact Prod.ext h1 (h2.symm.trans h1)

/-- Counterexample on $\mathbb{Z} \times \mathbb{Z}$ to Lemma 2.3 Case 2 (`Draft2.tex`,
lines 267–272): `errataA` and `errataB` are isomorphic infinite cyclic complements of `errataG`
and `errataH` with $D = G \cap H = \{0\}$ and $G / D \cong \mathbb{Z}$ infinite cyclic, yet at
$u = 0 \in (G \setminus H) \cup \{0\}$ the coset $0 + D$ fails to generate $G / D$ while no
$\tilde{u} \in G \setminus H$ and $n > 1$ satisfy $0 - n \cdot \tilde{u} \in D$. -/
theorem lemma_2_3_case2_zero_counterexample :
    IsCompl errataA errataG ∧
    IsCompl errataB errataH ∧
    (IsAddCyclic errataA ∧ IsAddCyclic errataB) ∧
    Nonempty (errataA ≃+ errataB) ∧
    errataG ⊓ errataH = ⊥ ∧
    Infinite (errataG ⧸ (errataG ⊓ errataH).comap errataG.subtype) ∧
    ((0 : ℤ × ℤ) ∈ errataG ∧ (0 : ℤ × ℤ) ∈ errataH) ∧
    AddSubgroup.zmultiples (QuotientAddGroup.mk
      (s := (errataG ⊓ errataH).comap errataG.subtype) (0 : errataG)) ≠ ⊤ ∧
    ¬ ∃ uTilde ∈ errataG, uTilde ∉ errataH ∧
      ∃ n : ℕ, 1 < n ∧ (0 : ℤ × ℤ) - (n : ℤ) • uTilde ∈ errataG ⊓ errataH := by
  have hAG : IsCompl errataA errataG := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨le_antisymm (fun x hx ↦ Prod.ext ((mem_errataG_iff x).mp hx.2)
      ((mem_errataA_iff x).mp hx.1)) bot_le, eq_top_iff.mpr fun x _ ↦
      AddSubgroup.mem_sup.mpr ⟨(x.1, 0), (mem_errataA_iff _).mpr rfl,
        (0, x.2), (mem_errataG_iff _).mpr rfl, by ext <;> simp⟩⟩
  have hBH : IsCompl errataB errataH := by
    rw [errataB_def, isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨le_antisymm (fun x hx ↦ ?_) bot_le, eq_top_iff.mpr fun x _ ↦
      AddSubgroup.mem_sup.mpr ⟨(x.1 - x.2, 0), (mem_errataA_iff _).mpr rfl,
        (x.2, x.2), (mem_errataH_iff _).mpr rfl, by ext <;> simp⟩⟩
    have h2 := (mem_errataA_iff x).mp hx.1
    exact Prod.ext (by simpa [h2] using (mem_errataH_iff x).mp hx.2) h2
  have hD : errataG ⊓ errataH = ⊥ := errataG_inf_errataH_eq_bot
  let D : AddSubgroup errataG := (errataG ⊓ errataH).comap errataG.subtype
  have hD_bot : D = ⊥ := by
    ext x
    change x.1 ∈ errataG ⊓ errataH ↔ x = 0
    rw [hD, AddSubgroup.mem_bot, Subtype.ext_iff]
    rfl
  have hinfQ : Infinite (errataG ⧸ D) := by
    let f : ℕ → errataG ⧸ D :=
      fun n ↦ QuotientAddGroup.mk ⟨((0 : ℤ), (n : ℤ)), (mem_errataG_iff _).mpr rfl⟩
    refine Infinite.of_injective f fun m n hmn ↦ ?_
    have hmem : -⟨((0 : ℤ), (m : ℤ)), (mem_errataG_iff _).mpr rfl⟩ +
        ⟨((0 : ℤ), (n : ℤ)), (mem_errataG_iff _).mpr rfl⟩ ∈ D :=
      QuotientAddGroup.eq.mp hmn
    rw [hD_bot, AddSubgroup.mem_bot] at hmem
    have hsnd := congrArg (fun x : errataG ↦ x.1.2) hmem
    simp only [AddSubgroup.coe_add, NegMemClass.coe_neg, ZeroMemClass.coe_zero,
      Prod.snd_add, Prod.snd_neg, Prod.snd_zero] at hsnd
    omega
  have hnotGen :
      AddSubgroup.zmultiples (QuotientAddGroup.mk (s := D) (0 : errataG)) ≠ ⊤ := by
    intro htop
    have hbot : (⊥ : AddSubgroup (errataG ⧸ D)) = ⊤ := by
      simp [QuotientAddGroup.mk_zero, AddSubgroup.zmultiples_zero_eq_bot] at htop
    have _ : Subsingleton (errataG ⧸ D) :=
      subsingleton_iff.mpr fun x y ↦ by
        have hx : x ∈ (⊥ : AddSubgroup (errataG ⧸ D)) := hbot ▸ trivial
        have hy : y ∈ (⊥ : AddSubgroup (errataG ⧸ D)) := hbot ▸ trivial
        rw [AddSubgroup.mem_bot] at hx hy
        exact hx.trans hy.symm
    exact false_of_nontrivial_of_subsingleton (errataG ⧸ D)
  have hnoWit : ¬ ∃ uTilde ∈ errataG, uTilde ∉ errataH ∧
      ∃ n : ℕ, 1 < n ∧ (0 : ℤ × ℤ) - (n : ℤ) • uTilde ∈ errataG ⊓ errataH := by
    rintro ⟨uTilde, huG, huH, n, hn, hdiv⟩
    rw [hD, AddSubgroup.mem_bot, zero_sub, neg_eq_zero] at hdiv
    have hu1 : uTilde.1 = 0 := (mem_errataG_iff uTilde).mp huG
    have hu2n : (n : ℤ) * uTilde.2 = 0 := by
      simpa using congrArg Prod.snd hdiv
    have hn0 : (n : ℤ) ≠ 0 := by omega
    have hu2 : uTilde.2 = 0 := (mul_eq_zero.mp hu2n).resolve_left hn0
    exact huH ((mem_errataH_iff uTilde).mpr (hu1.trans hu2.symm))
  refine ⟨hAG, hBH, ⟨?_, ?_⟩, ⟨AddEquiv.refl _⟩, hD, hinfQ,
    ⟨errataG.zero_mem, errataH.zero_mem⟩, hnotGen, hnoWit⟩
  · rw [errataA_def]; infer_instance
  · rw [errataB_def, errataA_def]; infer_instance

/-- Counterexample on $\mathbb{Z} \times \mathbb{Z}$ to the $\omega$-search in the proof of
Lemma 2.4 (`Draft2.tex`, line 288): $u_0 = (0, 1)$ satisfies
$G = \langle u_0 \rangle \oplus (G \cap H)$, yet for $g_0 = (0, -1) \in G$ no $k \in \mathbb{N}$
satisfies $g_0 - k \cdot u_0 \in G \cap H$, whereas $k = -1 \in \mathbb{Z}$ witnesses
$g_0 - k \cdot u_0 \in G \cap H$. -/
theorem lemma_2_4_nat_search_counterexample :
    let u₀ : ℤ × ℤ := (0, 1)
    let g₀ : ℤ × ℤ := (0, -1)
    u₀ ∈ errataG ∧
    (AddSubgroup.zmultiples u₀ ⊔ (errataG ⊓ errataH) = errataG ∧
      Disjoint (AddSubgroup.zmultiples u₀) (errataG ⊓ errataH)) ∧
    g₀ ∈ errataG ∧
    (¬ ∃ k : ℕ, g₀ - (k : ℤ) • u₀ ∈ errataG ⊓ errataH) ∧
    (∃ k : ℤ, g₀ - k • u₀ ∈ errataG ⊓ errataH) := by
  dsimp only
  have hD : errataG ⊓ errataH = ⊥ := errataG_inf_errataH_eq_bot
  refine ⟨(mem_errataG_iff _).mpr rfl,
    ⟨by rw [← errataG_def, hD, sup_bot_eq], by rw [hD]; exact disjoint_bot_right⟩,
    (mem_errataG_iff _).mpr rfl, ?_, ⟨-1, ?_⟩⟩
  · rintro ⟨k, hk⟩
    rw [hD, AddSubgroup.mem_bot] at hk
    have hsnd := congrArg Prod.snd hk
    simp at hsnd
    omega
  · rw [hD, AddSubgroup.mem_bot]
    ext <;> simp

/-! ### Mixed computable numbering on $\mathbb{Z}_2 \times \mathbb{Z}$ and joint non-vacuity -/

/-- Explicit computable bijection $\mathbb{N} \simeq \mathbb{Z}_2 \times \mathbb{Z}$ pairing the
parity bit `n % 2` in $\mathbb{Z}_2$ with `Equiv.intEquivNat.symm (n / 2)` in $\mathbb{Z}$. -/
def νMix : ℕ ≃ ZMod 2 × ℤ where
  toFun n := (((n % 2 : ℕ) : ZMod 2), Equiv.intEquivNat.symm (n / 2))
  invFun p := 2 * Equiv.intEquivNat p.2 + p.1.val
  left_inv n := by
    simp only [Equiv.apply_symm_apply, ZMod.val_natCast,
      Nat.mod_mod_of_dvd n (dvd_refl 2)]
    exact Nat.div_add_mod n 2
  right_inv p := by
    rcases p with ⟨x, z⟩
    have hx : x.val < 2 := ZMod.val_lt x
    have hmod : (2 * Equiv.intEquivNat z + x.val) % 2 = x.val := by omega
    have hdiv : (2 * Equiv.intEquivNat z + x.val) / 2 = Equiv.intEquivNat z := by omega
    ext
    · change (((2 * Equiv.intEquivNat z + x.val) % 2 : ℕ) : ZMod 2) = x
      rw [hmod, ZMod.natCast_zmod_val]
    · change Equiv.intEquivNat.symm ((2 * Equiv.intEquivNat z + x.val) / 2) = z
      rw [hdiv, Equiv.symm_apply_apply]

/-- Definitional unfolding of `νMix`. -/
theorem νMix_def :
    νMix =
      { toFun := fun n ↦ (((n % 2 : ℕ) : ZMod 2), Equiv.intEquivNat.symm (n / 2))
        invFun := fun p ↦ 2 * Equiv.intEquivNat p.2 + p.1.val
        left_inv := fun n ↦ by
          change νMix.symm (νMix n) = n; exact νMix.symm_apply_apply n
        right_inv := fun p ↦ by
          change νMix (νMix.symm p) = p; exact νMix.apply_symm_apply p } := by
  ext n <;> rfl

/-- Forward evaluation of `νMix`. -/
@[simp]
theorem νMix_apply (n : ℕ) :
    νMix n = (((n % 2 : ℕ) : ZMod 2), Equiv.intEquivNat.symm (n / 2)) := by
  rfl

/-- Inverse evaluation of `νMix`. -/
@[simp]
theorem νMix_symm_apply (p : ZMod 2 × ℤ) :
    νMix.symm p = 2 * Equiv.intEquivNat p.2 + p.1.val := by
  rfl

private theorem primrec_natSumNatEquivNat : Primrec Equiv.natSumNatEquivNat := by
  have h : Primrec (Sum.elim (2 * ·) (2 * · + 1) : ℕ ⊕ ℕ → ℕ) :=
    Primrec.sumCasesOn Primrec.id
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
  exact h.of_eq fun s ↦ by cases s <;> simp [Equiv.natSumNatEquivNat_apply]

private theorem computable_intEquivNat_symm : Computable Equiv.intEquivNat.symm :=
  Equiv.computable_symm_of_computable
    (primrec_natSumNatEquivNat.comp Computability.primrec_intEquivNatSumNat).to_comp

private theorem computable_νMix : Computable (νMix : ℕ → ZMod 2 × ℤ) := by
  have h1 : Computable (fun n : ℕ ↦ ((n % 2 : ℕ) : ZMod 2)) :=
    Computable.natCast (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)).to_comp
  have h2 : Computable (fun n : ℕ ↦ Equiv.intEquivNat.symm (n / 2)) :=
    computable_intEquivNat_symm.comp
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
  exact (h1.pair h2).of_eq fun n ↦ by rfl

private theorem computable_νMix_symm : Computable (νMix.symm : ZMod 2 × ℤ → ℕ) :=
  Equiv.computable_symm_of_computable computable_νMix

private theorem mem_counterexampleA_iff (x : ZMod 2 × ℤ) : x ∈ counterexampleA ↔ x.2 = 0 := by
  rw [counterexampleA_def, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨_, hk⟩ ↦ by simpa using congrArg Prod.snd hk.symm,
    fun hx2 ↦ ⟨(x.1.val : ℤ), Prod.ext (by simp) (by simp [hx2])⟩⟩

private theorem mem_counterexampleG_iff (x : ZMod 2 × ℤ) : x ∈ counterexampleG ↔ x.1 = 0 := by
  rw [counterexampleG_def, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨_, hk⟩ ↦ by simpa using congrArg Prod.fst hk.symm,
    fun hx1 ↦ ⟨x.2, Prod.ext (by simp [hx1]) (by simp)⟩⟩

private theorem mem_counterexampleH_iff (x : ZMod 2 × ℤ) :
    x ∈ counterexampleH ↔ x.1 = (x.2 : ZMod 2) := by
  rw [counterexampleH_def, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ⟨x.2, Prod.ext (by simpa using hx.symm) (by simp)⟩⟩
  rw [← (by simpa using congrArg Prod.fst hk : (k : ZMod 2) = x.1),
    (by simpa using congrArg Prod.snd hk : k = x.2)]

private theorem isCompl_comap_addEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) {S T : AddSubgroup N} (hST : IsCompl S T) :
    IsCompl (S.comap e.toAddMonoidHom) (T.comap e.toAddMonoidHom) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨le_antisymm (fun x hx ↦ e.injective ?_) bot_le, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · have hbot : e x ∈ S ⊓ T := ⟨hx.1, hx.2⟩
    rw [hST.disjoint.eq_bot, AddSubgroup.mem_bot] at hbot
    simp [hbot]
  · have hex : e x ∈ S ⊔ T := by rw [hST.codisjoint.eq_top]; trivial
    rcases AddSubgroup.mem_sup.mp hex with ⟨s, hs, t, ht, hst⟩
    refine AddSubgroup.mem_sup.mpr ⟨e.symm s, ?_, e.symm t, ?_, ?_⟩
    · change e (e.symm s) ∈ S; simpa using hs
    · change e (e.symm t) ∈ T; simpa using ht
    · apply e.injective; simpa [map_add] using hst

private def subgroupEquivOfEq {G : Type*} [AddCommGroup G] {S T : AddSubgroup G}
    (h : S = T) : S ≃+ T where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def comapAddEquivSubgroup {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (S : AddSubgroup N) : S.comap e.toAddMonoidHom ≃+ S where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, by change e (e.symm y.1) ∈ S; rw [e.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)

private def counterexampleAEquivZMod2 : counterexampleA ≃+ ZMod 2 where
  toFun x := x.1.1
  invFun z := ⟨(z, 0), (mem_counterexampleA_iff _).mpr rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl ((mem_counterexampleA_iff _).mp x.2).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem isAddCyclic_of_addEquiv' {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) [hM : IsAddCyclic M] : IsAddCyclic N := by
  obtain ⟨g, hg⟩ := hM.exists_generator
  refine ⟨⟨e g, fun y ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := hg (e.symm y)
  exact ⟨k, by simpa [map_zsmul] using congrArg e hk⟩

/-- Joint non-vacuity witness on the computable numbering of $\mathbb{Z}_2 \times \mathbb{Z}$
via `νMix` matching `counterexampleA`, `counterexampleB`, `counterexampleG`, `counterexampleH`:
produces explicit indices `(e, a, b, g, h, fIdx, aGens, bGens)` satisfying all hypotheses of both
`cyclic_walker_cancellation` and `deveau_uniform_finite_cancellation` (including infinite mixed
ambient group, nontrivial finite cyclic summands of order $2$, and complementary infinite cyclic
summands), and directly instantiates both cancellation theorems on these indices. -/
theorem exists_nonvacuous_cyclic_and_deveau_witness :
    ∃ (e a b g h fIdx : ℕ) (aGens bGens : List ℕ)
      (he : IsCompAbelianGroupIndex e)
      (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
      (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h),
      Nonempty (CompGroup he ≃+ ZMod 2 × ℤ) ∧
      IsCompl (compSubgroup he ha) (compSubgroup he hg) ∧
      IsCompl (compSubgroup he hb) (compSubgroup he hh) ∧
      IsAddCyclic (compSubgroup he ha) ∧
      Finite (compSubgroup he ha) ∧
      Finite (compSubgroup he hb) ∧
      2 = Nat.card (compSubgroup he ha) ∧
      IsGroupIsoIndex he ha hb fIdx ∧
      IsSubgroupGeneratorList he ha aGens ∧
      IsSubgroupGeneratorList he hb bGens ∧
      (∃ idx₁ ∈ cyclicCancelFun (e, a, b, g, h), IsGroupIsoIndex he hg hh idx₁) ∧
      IsGroupIsoIndex he hg hh (deveauUniformCancelIndex e a b g h fIdx aGens bGens) ∧
      IsGroupIsoIndex he hg hh
        (deveau_uniform_finite_cancellation.choose (e, a, b, g, h, fIdx, aGens, bGens)) := by
  let zeroCode : Unit → ℕ := fun _ ↦ νMix.symm 0
  let addCode : Unit → ℕ × ℕ → ℕ := fun _ p ↦ νMix.symm (νMix p.1 + νMix p.2)
  let negCode : Unit → ℕ → ℕ := fun _ i ↦ νMix.symm (-νMix i)
  have hzero_comp : Computable zeroCode := Computable.const (νMix.symm 0)
  have hadd_comp : Computable₂ addCode :=
    Computable₂.mk <|
      computable_νMix_symm.comp
        ((computable_νMix.comp (Computable.fst.comp Computable.snd)).add
          (computable_νMix.comp (Computable.snd.comp Computable.snd)))
  have hneg_comp : Computable₂ negCode :=
    Computable₂.mk <| computable_νMix_symm.comp (computable_νMix.comp Computable.snd).neg
  obtain ⟨eIdx, _, heFun, hdomFun, eqvFun, heqvFun⟩ :=
    exists_groupIndex_of_computable_equiv (α := Unit) (G := fun _ ↦ ZMod 2 × ℤ)
      (fun _ ↦ νMix) hzero_comp hadd_comp hneg_comp
      (fun _ ↦ νMix.apply_symm_apply 0)
      (fun _ i j ↦ νMix.apply_symm_apply (νMix i + νMix j))
      (fun _ i ↦ νMix.apply_symm_apply (-νMix i))
  have hpredA : ComputablePred (fun p : Unit × ℕ ↦
      eqvFun p.1 ⟨p.2, by simp [hdomFun p.1]⟩ ∈ counterexampleA) :=
    (((Computable.snd.comp (computable_νMix.comp Computable.snd)).computablePred_eq
      (Computable.const (0 : ℤ))).of_eq fun p ↦ by
        rw [heqvFun p.1, mem_counterexampleA_iff])
  have hpredG : ComputablePred (fun p : Unit × ℕ ↦
      eqvFun p.1 ⟨p.2, by simp [hdomFun p.1]⟩ ∈ counterexampleG) :=
    (((Computable.fst.comp (computable_νMix.comp Computable.snd)).computablePred_eq
      (Computable.const (0 : ZMod 2))).of_eq fun p ↦ by
        rw [heqvFun p.1, mem_counterexampleG_iff])
  have hpredH : ComputablePred (fun p : Unit × ℕ ↦
      eqvFun p.1 ⟨p.2, by simp [hdomFun p.1]⟩ ∈ counterexampleH) :=
    (((Computable.fst.comp (computable_νMix.comp Computable.snd)).computablePred_eq
      (Computable.snd.comp (computable_νMix.comp Computable.snd)).intCast).of_eq fun p ↦ by
        rw [heqvFun p.1, mem_counterexampleH_iff])
  obtain ⟨aIdx, _, haFun, haMem, haSub⟩ :=
    exists_subgroupIndex_of_computablePred heFun hdomFun eqvFun (fun _ ↦ counterexampleA) hpredA
  obtain ⟨gIdx, _, hgFun, _, hgSub⟩ :=
    exists_subgroupIndex_of_computablePred heFun hdomFun eqvFun (fun _ ↦ counterexampleG) hpredG
  obtain ⟨hIdx, _, hhFun, _, hhSub⟩ :=
    exists_subgroupIndex_of_computablePred heFun hdomFun eqvFun (fun _ ↦ counterexampleH) hpredH
  let e := eIdx ()
  let a := aIdx ()
  let b := aIdx ()
  let g := gIdx ()
  let h := hIdx ()
  let he := heFun ()
  let ha := haFun ()
  let hb := haFun ()
  let hg := hgFun ()
  let hh := hhFun ()
  let eqv := eqvFun ()
  have hdom : compSet (groupDomIdx e) = Set.univ := hdomFun ()
  have heqv : ∀ x : CompGroup he, eqv x = νMix x.val := heqvFun ()
  have haEq : compSubgroup he ha = counterexampleA.comap eqv.toAddMonoidHom := haSub ()
  have hbEq : compSubgroup he hb = counterexampleB.comap eqv.toAddMonoidHom := by
    rw [counterexampleB_def]; exact haEq
  have hgEq : compSubgroup he hg = counterexampleG.comap eqv.toAddMonoidHom := hgSub ()
  have hhEq : compSubgroup he hh = counterexampleH.comap eqv.toAddMonoidHom := hhSub ()
  obtain ⟨hAG0, hBH0, _, _, _, _, _, _⟩ := lemma_2_2_finite_cyclic_counterexample
  have hAG : IsCompl (compSubgroup he ha) (compSubgroup he hg) := by
    rw [haEq, hgEq]; exact isCompl_comap_addEquiv eqv hAG0
  have hBH : IsCompl (compSubgroup he hb) (compSubgroup he hh) := by
    rw [hbEq, hhEq]; exact isCompl_comap_addEquiv eqv hBH0
  have heA : compSubgroup he ha ≃+ ZMod 2 :=
    (subgroupEquivOfEq haEq).trans
      ((comapAddEquivSubgroup eqv counterexampleA).trans counterexampleAEquivZMod2)
  have hA_cyc : IsAddCyclic (compSubgroup he ha) := isAddCyclic_of_addEquiv' heA.symm
  have hA_fin : Finite (compSubgroup he ha) := Finite.of_equiv (ZMod 2) heA.symm.toEquiv
  have hB_fin : Finite (compSubgroup he hb) := hA_fin
  have hA_card : 2 = Nat.card (compSubgroup he ha) := by
    rw [← Nat.card_zmod 2, Nat.card_congr heA.toEquiv]
  have hiso : IsGroupIsoIndex he ha hb idGroupIsoIndex := isGroupIsoIndex_id he ha hb rfl
  let genCode : ℕ := νMix.symm ((1 : ZMod 2), (0 : ℤ))
  have hgen_prop : genCode ∈ compSet (groupDomIdx e) := by rw [hdom]; trivial
  let genG : CompGroup he := ⟨genCode, hgen_prop⟩
  have hgen_mem_set : genCode ∈ compSet a := by
    rw [haMem () genCode, heqvFun ()]
    change νMix (νMix.symm ((1 : ZMod 2), (0 : ℤ))) ∈ counterexampleA
    rw [νMix.apply_symm_apply, mem_counterexampleA_iff]
  have haGens : IsSubgroupGeneratorList he ha [genCode] := by
    rw [isSubgroupGeneratorList_def]
    refine ⟨fun c hc ↦ ?_, le_antisymm ((AddSubgroup.closure_le _).mpr ?_) ?_⟩
    · rcases List.mem_singleton.mp hc with rfl
      exact hgen_mem_set
    · intro x hx
      rw [Set.mem_ofPred_eq, List.mem_singleton] at hx
      rw [SetLike.mem_coe, mem_compSubgroup_iff, hx]
      exact hgen_mem_set
    · intro x hx
      rw [haEq] at hx
      have heqx : eqv x ∈ counterexampleA := hx
      rw [counterexampleA_def, AddSubgroup.mem_zmultiples_iff] at heqx
      rcases heqx with ⟨k, hk⟩
      have hgen_set : genG ∈ {y : CompGroup he | y.val ∈ [genCode]} :=
        List.mem_singleton.mpr rfl
      have heq_x : k • genG = x := eqv.injective <| by
        rw [map_zsmul, heqv genG]
        change k • νMix (νMix.symm ((1 : ZMod 2), (0 : ℤ))) = eqv x
        rw [νMix.apply_symm_apply, hk]
      rw [← heq_x]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure hgen_set) k
  have hbGens : IsSubgroupGeneratorList he hb [genCode] := haGens
  have hcyc_inst :
      ∃ idx₁ ∈ cyclicCancelFun (e, a, b, g, h), IsGroupIsoIndex he hg hh idx₁ :=
    cyclic_walker_cancellation he ha hb hg hh hAG hBH ⟨AddEquiv.refl _⟩ hA_cyc
  have hdev_idx :
      IsGroupIsoIndex he hg hh
        (deveauUniformCancelIndex e a b g h idGroupIsoIndex [genCode] [genCode]) :=
    isGroupIsoIndex_deveauUniformCancelIndex e a b g h idGroupIsoIndex [genCode] [genCode]
      he ha hb hg hh hAG hBH hA_fin hB_fin hiso haGens hbGens
  have hdev_thm :
      IsGroupIsoIndex he hg hh
        (deveau_uniform_finite_cancellation.choose
          (e, a, b, g, h, idGroupIsoIndex, [genCode], [genCode])) :=
    deveau_uniform_finite_cancellation.choose_spec.2
      e a b g h idGroupIsoIndex [genCode] [genCode]
      he ha hb hg hh hAG hBH hA_fin hB_fin hiso haGens hbGens
  exact ⟨e, a, b, g, h, idGroupIsoIndex, [genCode], [genCode], he, ha, hb, hg, hh,
    ⟨eqv⟩, hAG, hBH, hA_cyc, hA_fin, hB_fin, hA_card, hiso, haGens, hbGens,
    hcyc_inst, hdev_idx, hdev_thm⟩

end Papers.arxiv_2309_01844
