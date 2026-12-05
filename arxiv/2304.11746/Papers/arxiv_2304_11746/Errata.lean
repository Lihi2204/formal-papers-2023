module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Amartya Goswami, "Terminal spaces of monoids", arXiv:2304.11746,
   https://arxiv.org/abs/2304.11746, Commun. Korean Math. Soc. 39(1) (2024), 259-266.
   Original paper copyright (c) 2023 Amartya Goswami, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2304_11746.Topology

/-!
# Counterexamples to Section 2 Errata

This module constructs explicit finite commutative-monoid counterexamples (on `ZMod 4`, `ZMod 6`,
and `ZMod 30`) refuting the five false literal statements in Section 2 of Amartya Goswami,
*Terminal spaces of monoids* (`arXiv:2304.11746`):

1. **Proposition 2.2 (forward direction, lines 118--123)**: `hkClosureOn F` can be a Kuratowski
   closure operator on a singleton class `F = {I₀}` even when `I₀` is not strongly irreducible
   (on `ZMod 6` with `I₀ = {0}`, `J = ⟨2⟩`, `K = ⟨3⟩`).
2. **Lemma 2.3(3) (line 135)**: $\mathcal{HK}(X) \cup \mathcal{HK}(X') = \mathcal{HK}(X \cap X')$
   fails for nonempty subsets $X, X'$ (even when $X \cap X'$ is nonempty) on `ZMod 6`.
3. **Lemma 2.3(4) (line 137)**: $\bigcap_{\lambda} \mathcal{HK}(X_\lambda) =
   \mathcal{HK}(\bigcap_{\lambda} X_\lambda)$ fails for nonempty families $\{X_\lambda\}$ (even
   when $\bigcap_\lambda X_\lambda$ is nonempty) on `ZMod 30`.
4. **Lemma 2.3(5) (line 139)**: literal $\mathcal{HK}(X) \subseteq \mathcal{HK}(\langle X \rangle)
   \subseteq \mathcal{HK}(\sqrt{\langle X \rangle})$ (applying $\mathcal{HK}$ for the hull
   operator $\mathcal{H}$ on subsets/ideals of `M`) reverses the valid inclusion
   $\mathcal{H}(\sqrt{\langle S \rangle}) \subseteq \mathcal{H}(\langle S \rangle) =
   \mathcal{H}(S)$, failing for $S = \{0\}$ on `ZMod 4`.
5. **Proposition 2.12 (lines 250--258)**: both parts literally swap `Max(M)` and `Spec(M)` (or
   $\sqrt[p]{M}$ and $\sqrt[m]{M}$), and both literal equivalences fail on `ZMod 6`.

All declarations are isolated inside `namespace Papers.arxiv_2304_11746`, and all helper
definitions and lemmas are `private`.

## Main declarations

- `Papers.arxiv_2304_11746.erratum_prop2_2_forward_false`
- `Papers.arxiv_2304_11746.erratum_prop2_2_forward_proper_false`
- `Papers.arxiv_2304_11746.erratum_lemma2_3_3_false`
- `Papers.arxiv_2304_11746.erratum_lemma2_3_3_nonempty_inter_false`
- `Papers.arxiv_2304_11746.erratum_lemma2_3_4_false`
- `Papers.arxiv_2304_11746.erratum_lemma2_3_5_zmod4_witness`
- `Papers.arxiv_2304_11746.erratum_lemma2_3_5_false`
- `Papers.arxiv_2304_11746.erratum_lemma2_3_5_hull_false`
- `Papers.arxiv_2304_11746.erratum_prop2_12_part1_false`
- `Papers.arxiv_2304_11746.erratum_prop2_12_part2_false`

## Source correspondence

- `main.tex` (`arXiv:2304.11746`), Section 2:
  Proposition 2.2 (lines 118--123), Lemma 2.3(3)--(5) (, lines 135--139),
  and Proposition 2.12(1)--(2) (lines 250--266).
-/

public section

namespace Papers.arxiv_2304_11746

open Set TopologicalSpace
open scoped Papers.arxiv_2304_11746

section PrivateHelpers

private theorem not_isUnit_of_mul_eq_zero {R : Type*} [Ring R] {a b : R}
    (hb : b ≠ 0) (hab : b * a = 0) : ¬ IsUnit a := by
  rintro ⟨u, rfl⟩
  apply hb
  calc b = b * ((u : R) * (u⁻¹ : Rˣ)) := by simp
    _ = (b * u) * (u⁻¹ : Rˣ) := by rw [mul_assoc]
    _ = 0 := by rw [hab, zero_mul]

private def zmodVal {n : ℕ} (x : ZMod (n + 1)) : ℕ :=
  Fin.val x

private theorem zmodVal_mul {n : ℕ} (a b : ZMod (n + 1)) :
    zmodVal (a * b) = (zmodVal a * zmodVal b) % (n + 1) :=
  Fin.val_mul a b

private theorem zmodVal_one {n : ℕ} :
    zmodVal (1 : ZMod (n + 1)) = 1 % (n + 1) :=
  Fin.val_one' (n := n + 1)

private def zmodPrimeIdeal (n p : ℕ) (hdvd : p ∣ n + 1) :
    SemigroupIdeal (ZMod (n + 1)) where
  carrier := {x : ZMod (n + 1) | p ∣ zmodVal x}
  smul_mem' m x hx := by
    change p ∣ zmodVal (m * x)
    rw [zmodVal_mul, Nat.dvd_mod_iff hdvd]
    exact dvd_mul_of_dvd_right hx _

private theorem mem_zmodPrimeIdeal_iff {n p : ℕ} (hdvd : p ∣ n + 1)
    {x : ZMod (n + 1)} :
    x ∈ zmodPrimeIdeal n p hdvd ↔ p ∣ zmodVal x :=
  Iff.rfl

private theorem dvd_mul_two_or (a b : ℕ) (h : 2 ∣ a * b) : 2 ∣ a ∨ 2 ∣ b := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod] at h
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  have hfin : ∀ x y : Fin 2, (x.1 * y.1) % 2 = 0 → x.1 = 0 ∨ y.1 = 0 := by decide
  exact hfin ⟨a % 2, Nat.mod_lt a (by decide)⟩ ⟨b % 2, Nat.mod_lt b (by decide)⟩ h

private theorem dvd_mul_three_or (a b : ℕ) (h : 3 ∣ a * b) : 3 ∣ a ∨ 3 ∣ b := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod] at h
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  have hfin : ∀ x y : Fin 3, (x.1 * y.1) % 3 = 0 → x.1 = 0 ∨ y.1 = 0 := by decide
  exact hfin ⟨a % 3, Nat.mod_lt a (by decide)⟩ ⟨b % 3, Nat.mod_lt b (by decide)⟩ h

private theorem isPrimeIdeal_zmodPrimeIdeal {n p : ℕ} (hp : 1 < p)
    (hpMul : ∀ a b : ℕ, p ∣ a * b → p ∣ a ∨ p ∣ b)
    (hdvd : p ∣ n + 1) : IsPrimeIdeal (zmodPrimeIdeal n p hdvd) := by
  refine isPrimeIdeal_iff.mpr ⟨ne_top_iff_one_notMem.mpr ?_, fun a b hab ↦ ?_⟩
  · rw [mem_zmodPrimeIdeal_iff, zmodVal_one]
    have hlt : 1 < n + 1 := lt_of_lt_of_le hp (Nat.le_of_dvd (Nat.succ_pos n) hdvd)
    rw [Nat.mod_eq_of_lt hlt]
    exact fun h1 ↦ hp.ne' (Nat.dvd_one.mp h1)
  · rw [mem_zmodPrimeIdeal_iff, zmodVal_mul, Nat.dvd_mod_iff hdvd] at hab
    exact hpMul _ _ hab

private theorem isPrimeIdeal_sup {M : Type*} [CommMonoid M] {P Q : SemigroupIdeal M}
    (hP : IsPrimeIdeal P) (hQ : IsPrimeIdeal Q) : IsPrimeIdeal (P ⊔ Q) := by
  refine isPrimeIdeal_iff.mpr ⟨ne_top_iff_one_notMem.mpr ?_, fun a b hab ↦ ?_⟩
  · rw [mem_sup_iff]
    rintro (h1 | h1)
    · exact (ne_top_iff_one_notMem.mp hP.ne_top) h1
    · exact (ne_top_iff_one_notMem.mp hQ.ne_top) h1
  · rcases mem_sup_iff.mp hab with h | h
    · exact (hP.mem_or_mem h).imp (fun ha ↦ mem_sup_iff.mpr (Or.inl ha))
        (fun hb ↦ mem_sup_iff.mpr (Or.inl hb))
    · exact (hQ.mem_or_mem h).imp (fun ha ↦ mem_sup_iff.mpr (Or.inr ha))
        (fun hb ↦ mem_sup_iff.mpr (Or.inr hb))

end PrivateHelpers

/-! ### Erratum 1: Proposition 2.2 forward direction (lines 118--123) -/

section ErratumProp22

private def zeroIdealZMod6 : SemigroupIdeal (ZMod 6) :=
  SemigroupIdeal.closure ({(0 : ZMod 6)} : Set (ZMod 6))

private theorem mem_zeroIdealZMod6_iff {x : ZMod 6} : x ∈ zeroIdealZMod6 ↔ x = 0 := by
  rw [zeroIdealZMod6, mem_closure_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    rw [zero_mul]
  · rintro rfl
    exact dvd_refl 0

private theorem zeroIdealZMod6_ne_top : zeroIdealZMod6 ≠ ⊤ := by
  rw [ne_top_iff_one_notMem, mem_zeroIdealZMod6_iff]
  decide

private theorem hkClosureOn_singleton_eq_id {M : Type*} [CommMonoid M]
    (I₀ : SemigroupIdeal M) : hkClosureOn ({I₀} : Set (SemigroupIdeal M)) = id := by
  ext X J
  rw [id_eq, mem_hkClosureOn_iff]
  refine ⟨fun ⟨⟨K, hK⟩, _⟩ ↦ ?_, fun hJ ↦ ?_⟩
  · have hJK : J = K := Subtype.ext (J.2.trans K.2.symm)
    exact hJK ▸ hK
  · exact ⟨⟨J, hJ⟩, iInf₂_le J hJ⟩

private theorem not_isStronglyIrreducibleIdeal_zeroIdealZMod6 :
    ¬ IsStronglyIrreducibleIdeal zeroIdealZMod6 := by
  intro hsi
  let J := SemigroupIdeal.closure ({(2 : ZMod 6)} : Set (ZMod 6))
  let K := SemigroupIdeal.closure ({(3 : ZMod 6)} : Set (ZMod 6))
  have hJK : J ⊓ K ≤ zeroIdealZMod6 := by
    intro x hx
    rcases mem_inf_iff.mp hx with ⟨hxJ, hxK⟩
    obtain ⟨a, ha⟩ := mem_closure_singleton_iff.mp hxJ
    obtain ⟨b, hb⟩ := mem_closure_singleton_iff.mp hxK
    have hx2 : (2 : ZMod 6) * x = 0 := by
      have h23 : (2 : ZMod 6) * 3 = 0 := by decide
      rw [hb, ← mul_assoc, h23, zero_mul]
    have hx3 : (3 : ZMod 6) * x = 0 := by
      have h32 : (3 : ZMod 6) * 2 = 0 := by decide
      rw [ha, ← mul_assoc, h32, zero_mul]
    rw [mem_zeroIdealZMod6_iff]
    have h32one : (3 - 2 : ZMod 6) = 1 := by decide
    calc x = (3 - 2 : ZMod 6) * x := by rw [h32one, one_mul]
      _ = 3 * x - 2 * x := sub_mul 3 2 x
      _ = 0 := by rw [hx3, hx2, sub_self]
  rcases hsi.le_or_le hJK with hJI | hKI
  · have h2 : (2 : ZMod 6) ∈ zeroIdealZMod6 :=
      hJI (mem_closure_singleton_iff.mpr (dvd_refl 2))
    rw [mem_zeroIdealZMod6_iff] at h2
    exact absurd h2 (by decide)
  · have h3 : (3 : ZMod 6) ∈ zeroIdealZMod6 :=
      hKI (mem_closure_singleton_iff.mpr (dvd_refl 3))
    rw [mem_zeroIdealZMod6_iff] at h3
    exact absurd h3 (by decide)

/-- Counterexample showing that the forward implication of the Kuratowski-class criterion fails
in general: on `ZMod 6`, `hkClosureOn {I₀}` for `I₀ = ⟨0⟩` is the identity Kuratowski closure
operator, even though `I₀` is not strongly irreducible (`⟨2⟩ ⊓ ⟨3⟩ ≤ I₀`, while neither
`⟨2⟩ ≤ I₀` nor `⟨3⟩ ≤ I₀`). -/
theorem erratum_prop2_2_forward_false :
    ¬ ∀ (M : Type) [CommMonoid M] (F : Set (SemigroupIdeal M)),
      IsKuratowskiClosureOp (hkClosureOn F) →
        ∀ I ∈ F, ∀ J K : SemigroupIdeal M, J ⊓ K ≤ I → J ≤ I ∨ K ≤ I := by
  intro h
  have hkur :
      IsKuratowskiClosureOp (hkClosureOn ({zeroIdealZMod6} : Set (SemigroupIdeal (ZMod 6)))) := by
    rw [hkClosureOn_singleton_eq_id]
    exact isKuratowskiClosureOp_id
  have hsi : IsStronglyIrreducibleIdeal zeroIdealZMod6 :=
    isStronglyIrreducibleIdeal_iff.mpr ⟨zeroIdealZMod6_ne_top,
      h (ZMod 6) {zeroIdealZMod6} hkur zeroIdealZMod6 (mem_singleton _)⟩
  exact not_isStronglyIrreducibleIdeal_zeroIdealZMod6 hsi

/-- Even when the subclass `F` is restricted to proper ideals of `M`, the forward implication
of the Kuratowski-class criterion still fails on `ZMod 6` with `F = {⟨0⟩}`. -/
theorem erratum_prop2_2_forward_proper_false :
    ¬ ∀ (M : Type) [CommMonoid M] (F : Set (SemigroupIdeal M)),
      (∀ I ∈ F, I ≠ ⊤) → IsKuratowskiClosureOp (hkClosureOn F) →
        ∀ I ∈ F, ∀ J K : SemigroupIdeal M, J ⊓ K ≤ I → J ≤ I ∨ K ≤ I := by
  intro h
  have hprop : ∀ I ∈ ({zeroIdealZMod6} : Set (SemigroupIdeal (ZMod 6))), I ≠ ⊤ := by
    rintro I rfl
    exact zeroIdealZMod6_ne_top
  have hkur :
      IsKuratowskiClosureOp (hkClosureOn ({zeroIdealZMod6} : Set (SemigroupIdeal (ZMod 6)))) := by
    rw [hkClosureOn_singleton_eq_id]
    exact isKuratowskiClosureOp_id
  have hsi : IsStronglyIrreducibleIdeal zeroIdealZMod6 :=
    isStronglyIrreducibleIdeal_iff.mpr ⟨zeroIdealZMod6_ne_top,
      h (ZMod 6) {zeroIdealZMod6} hprop hkur zeroIdealZMod6 (mem_singleton _)⟩
  exact not_isStronglyIrreducibleIdeal_zeroIdealZMod6 hsi

end ErratumProp22

/-! ### Erratum 2: Lemma 2.3(3) (, line 135) -/

section ErratumLemma233

private def idealP2ZMod6 : SemigroupIdeal (ZMod 6) :=
  zmodPrimeIdeal 5 2 (by decide)

private def idealP3ZMod6 : SemigroupIdeal (ZMod 6) :=
  zmodPrimeIdeal 5 3 (by decide)

private def ptP2ZMod6 : TerminalSpace (ZMod 6) where
  asIdeal := idealP2ZMod6
  isStronglyIrreducible :=
    (isPrimeIdeal_zmodPrimeIdeal (by decide) dvd_mul_two_or (by decide)).isStronglyIrreducible

private def ptP3ZMod6 : TerminalSpace (ZMod 6) where
  asIdeal := idealP3ZMod6
  isStronglyIrreducible :=
    (isPrimeIdeal_zmodPrimeIdeal (by decide) dvd_mul_three_or (by decide)).isStronglyIrreducible

private theorem ptP2ZMod6_ne_ptP3ZMod6 : ptP2ZMod6 ≠ ptP3ZMod6 := by
  intro h
  have hmem : (2 : ZMod 6) ∈ idealP3ZMod6 := by
    have h2 : (2 : ZMod 6) ∈ ptP2ZMod6.asIdeal := by
      change 2 ∣ zmodVal (2 : ZMod 6)
      decide
    rw [h] at h2
    exact h2
  have hnot : ¬ (3 ∣ zmodVal (2 : ZMod 6)) := by decide
  exact hnot hmem

private theorem not_isUnit_three_zmod6 : ¬ IsUnit (3 : ZMod 6) :=
  not_isUnit_of_mul_eq_zero (b := (2 : ZMod 6)) (by decide) (by decide)

private theorem not_isUnit_two_zmod6 : ¬ IsUnit (2 : ZMod 6) :=
  not_isUnit_of_mul_eq_zero (b := (3 : ZMod 6)) (by decide) (by decide)

private theorem ptP2ZMod6_ne_nonunitsPoint : ptP2ZMod6 ≠ nonunitsPoint (ZMod 6) := by
  intro h
  have hmem : (3 : ZMod 6) ∈ ptP2ZMod6.asIdeal := by
    rw [h, nonunitsPoint_asIdeal, mem_nonunitsIdeal_iff]
    exact not_isUnit_three_zmod6
  have hnot : ¬ (2 ∣ zmodVal (3 : ZMod 6)) := by decide
  exact hnot hmem

private theorem lemma233_inter_eq :
    ({ptP2ZMod6, nonunitsPoint (ZMod 6)} ∩ {ptP3ZMod6, nonunitsPoint (ZMod 6)} :
        Set (TerminalSpace (ZMod 6))) =
      {nonunitsPoint (ZMod 6)} := by
  ext J
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, fun h ↦ ⟨Or.inr h, Or.inr h⟩⟩
  rintro ⟨rfl | rfl, hJ⟩
  · rcases hJ with h23 | h2n
    · exact False.elim (ptP2ZMod6_ne_ptP3ZMod6 h23)
    · exact False.elim (ptP2ZMod6_ne_nonunitsPoint h2n)
  · rfl

/-- Counterexample on `ZMod 6` showing that $\mathcal{HK}(X) \cup \mathcal{HK}(X')$ need not
equal $\mathcal{HK}(X \cap X')$, even when `X`, `X'`, and `X ∩ X'` are all nonempty
(`X = {P₂, nonunits}`, `X' = {P₃, nonunits}`). -/
theorem erratum_lemma2_3_3_nonempty_inter_false :
    ¬ ∀ (M : Type) [CommMonoid M] (X X' : Set (TerminalSpace M)),
      X.Nonempty → X'.Nonempty → (X ∩ X').Nonempty →
        hkClosure X ∪ hkClosure X' = hkClosure (X ∩ X') := by
  intro h
  let X : Set (TerminalSpace (ZMod 6)) := {ptP2ZMod6, nonunitsPoint (ZMod 6)}
  let X' : Set (TerminalSpace (ZMod 6)) := {ptP3ZMod6, nonunitsPoint (ZMod 6)}
  have hX : X.Nonempty := ⟨ptP2ZMod6, Or.inl rfl⟩
  have hX' : X'.Nonempty := ⟨ptP3ZMod6, Or.inl rfl⟩
  have hXX' : (X ∩ X').Nonempty := ⟨nonunitsPoint (ZMod 6), Or.inr rfl, Or.inr rfl⟩
  have heq := h (ZMod 6) X X' hX hX' hXX'
  have hmemL : ptP2ZMod6 ∈ hkClosure X ∪ hkClosure X' :=
    Or.inl (subset_hkClosure X (Or.inl rfl))
  rw [heq, lemma233_inter_eq, hkClosure_singleton, mem_idealHull_iff,
    nonunitsPoint_asIdeal] at hmemL
  have h3 : (3 : ZMod 6) ∈ ptP2ZMod6.asIdeal :=
    hmemL (mem_nonunitsIdeal_iff.mpr not_isUnit_three_zmod6)
  have hnot : ¬ (2 ∣ zmodVal (3 : ZMod 6)) := by decide
  exact hnot h3

/-- Counterexample refuting the identity `hkClosure X ∪ hkClosure X' = hkClosure (X ∩ X')`
for nonempty subsets `X, X' ⊆ TerminalSpace M`. -/
theorem erratum_lemma2_3_3_false :
    ¬ ∀ (M : Type) [CommMonoid M] (X X' : Set (TerminalSpace M)),
      X.Nonempty → X'.Nonempty → hkClosure X ∪ hkClosure X' = hkClosure (X ∩ X') :=
  fun h ↦ erratum_lemma2_3_3_nonempty_inter_false fun M _ X X' hX hX' _ ↦ h M X X' hX hX'

end ErratumLemma233

/-! ### Erratum 3: Lemma 2.3(4) (, line 137) -/

section ErratumLemma234

private def idealQ2ZMod30 : SemigroupIdeal (ZMod 30) :=
  zmodPrimeIdeal 29 2 (by decide)

private def idealQ3ZMod30 : SemigroupIdeal (ZMod 30) :=
  zmodPrimeIdeal 29 3 (by decide)

private def idealQ23ZMod30 : SemigroupIdeal (ZMod 30) :=
  idealQ2ZMod30 ⊔ idealQ3ZMod30

private theorem isPrimeIdeal_Q2ZMod30 : IsPrimeIdeal idealQ2ZMod30 :=
  isPrimeIdeal_zmodPrimeIdeal (by decide) dvd_mul_two_or (by decide)

private theorem isPrimeIdeal_Q3ZMod30 : IsPrimeIdeal idealQ3ZMod30 :=
  isPrimeIdeal_zmodPrimeIdeal (by decide) dvd_mul_three_or (by decide)

private def ptQ2ZMod30 : TerminalSpace (ZMod 30) where
  asIdeal := idealQ2ZMod30
  isStronglyIrreducible := isPrimeIdeal_Q2ZMod30.isStronglyIrreducible

private def ptQ3ZMod30 : TerminalSpace (ZMod 30) where
  asIdeal := idealQ3ZMod30
  isStronglyIrreducible := isPrimeIdeal_Q3ZMod30.isStronglyIrreducible

private def ptQ23ZMod30 : TerminalSpace (ZMod 30) where
  asIdeal := idealQ23ZMod30
  isStronglyIrreducible :=
    (isPrimeIdeal_sup isPrimeIdeal_Q2ZMod30 isPrimeIdeal_Q3ZMod30).isStronglyIrreducible

private theorem ptQ2ZMod30_ne_ptQ3ZMod30 : ptQ2ZMod30 ≠ ptQ3ZMod30 := by
  intro h
  have hmem : (2 : ZMod 30) ∈ idealQ3ZMod30 := by
    have h2 : (2 : ZMod 30) ∈ ptQ2ZMod30.asIdeal := by
      change 2 ∣ zmodVal (2 : ZMod 30)
      decide
    rw [h] at h2
    exact h2
  have hnot : ¬ (3 ∣ zmodVal (2 : ZMod 30)) := by decide
  exact hnot hmem

private theorem not_isUnit_five_zmod30 : ¬ IsUnit (5 : ZMod 30) :=
  not_isUnit_of_mul_eq_zero (b := (6 : ZMod 30)) (by decide) (by decide)

private theorem ptQ2ZMod30_ne_nonunitsPoint : ptQ2ZMod30 ≠ nonunitsPoint (ZMod 30) := by
  intro h
  have hmem : (5 : ZMod 30) ∈ ptQ2ZMod30.asIdeal := by
    rw [h, nonunitsPoint_asIdeal, mem_nonunitsIdeal_iff]
    exact not_isUnit_five_zmod30
  have hnot : ¬ (2 ∣ zmodVal (5 : ZMod 30)) := by decide
  exact hnot hmem

private def famZMod30 (b : Bool) : Set (TerminalSpace (ZMod 30)) :=
  if b then {ptQ2ZMod30, nonunitsPoint (ZMod 30)} else {ptQ3ZMod30, nonunitsPoint (ZMod 30)}

private theorem iInter_famZMod30 :
    (⋂ b : Bool, famZMod30 b) = {nonunitsPoint (ZMod 30)} := by
  ext J
  simp only [mem_iInter, Bool.forall_bool, famZMod30, Bool.false_eq_true, ↓reduceIte,
    mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, fun h ↦ ⟨Or.inr h, Or.inr h⟩⟩
  rintro ⟨hF, rfl | rfl⟩
  · rcases hF with h23 | h2n
    · exact False.elim (ptQ2ZMod30_ne_ptQ3ZMod30 h23)
    · exact False.elim (ptQ2ZMod30_ne_nonunitsPoint h2n)
  · rfl

/-- Counterexample on `ZMod 30` with index set `Bool` showing that `hkClosure` need not
commute with intersections: even when every `X b` and `⋂ b, X b` are nonempty,
`(⋂ b, hkClosure (X b)) ≠ hkClosure (⋂ b, X b)` because `Q₂ ⊔ Q₃ ∈ ⋂ b, hkClosure (X b)`
while `Q₂ ⊔ Q₃ ∉ hkClosure ({nonunitsPoint})`. -/
theorem erratum_lemma2_3_4_false :
    ¬ ∀ (M : Type) [CommMonoid M] (Λ : Type) [Nonempty Λ] (X : Λ → Set (TerminalSpace M)),
      (∀ i, (X i).Nonempty) → (⋂ i, hkClosure (X i)) = hkClosure (⋂ i, X i) := by
  intro h
  have hne : ∀ b : Bool, (famZMod30 b).Nonempty := by
    intro b
    cases b
    · exact ⟨ptQ3ZMod30, Or.inl rfl⟩
    · exact ⟨ptQ2ZMod30, Or.inl rfl⟩
  have heq := h (ZMod 30) Bool famZMod30 hne
  have hmemL : ptQ23ZMod30 ∈ ⋂ b : Bool, hkClosure (famZMod30 b) := by
    rw [mem_iInter, Bool.forall_bool]
    refine ⟨mem_hkClosure_iff.mpr ⟨hne false, ?_⟩, mem_hkClosure_iff.mpr ⟨hne true, ?_⟩⟩
    · exact (kernel_le_of_mem (Or.inl rfl)).trans le_sup_right
    · exact (kernel_le_of_mem (Or.inl rfl)).trans le_sup_left
  rw [heq, iInter_famZMod30, hkClosure_singleton, mem_idealHull_iff,
    nonunitsPoint_asIdeal] at hmemL
  have h5 : (5 : ZMod 30) ∈ idealQ23ZMod30 :=
    hmemL (mem_nonunitsIdeal_iff.mpr not_isUnit_five_zmod30)
  rw [idealQ23ZMod30, mem_sup_iff] at h5
  rcases h5 with h5_2 | h5_3
  · exact (by decide : ¬ (2 ∣ zmodVal (5 : ZMod 30))) h5_2
  · exact (by decide : ¬ (3 ∣ zmodVal (5 : ZMod 30))) h5_3

end ErratumLemma234

/-! ### Erratum 4: Lemma 2.3(5) (, line 139) -/

section ErratumLemma235

private def zeroIdealZMod4 : SemigroupIdeal (ZMod 4) :=
  SemigroupIdeal.closure ({(0 : ZMod 4)} : Set (ZMod 4))

private theorem mem_zeroIdealZMod4_iff {x : ZMod 4} : x ∈ zeroIdealZMod4 ↔ x = 0 := by
  rw [zeroIdealZMod4, mem_closure_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    rw [zero_mul]
  · rintro rfl
    exact dvd_refl 0

private theorem zmod4_two_mul_or_eq_two :
    ∀ x : ZMod 4, x ≠ 0 → x = 2 ∨ (2 : ZMod 4) * x = 2 := by
  decide

private theorem two_mem_of_ne_zero_zmod4 {J : SemigroupIdeal (ZMod 4)} {x : ZMod 4}
    (hxJ : x ∈ J) (hx0 : x ≠ 0) : (2 : ZMod 4) ∈ J := by
  rcases zmod4_two_mul_or_eq_two x hx0 with rfl | hmul
  · exact hxJ
  · rw [← hmul]
    exact J.mul_mem 2 hxJ

private theorem isStronglyIrreducibleIdeal_zeroIdealZMod4 :
    IsStronglyIrreducibleIdeal zeroIdealZMod4 := by
  rw [isStronglyIrreducibleIdeal_iff]
  refine ⟨ne_top_iff_one_notMem.mpr ?_, fun J K hJK ↦ ?_⟩
  · rw [mem_zeroIdealZMod4_iff]
    decide
  · by_contra! h
    obtain ⟨j, hjJ, hjI⟩ := IsConcreteLE.not_le_iff_exists.mp h.1
    obtain ⟨k, hkK, hkI⟩ := IsConcreteLE.not_le_iff_exists.mp h.2
    have h2J : (2 : ZMod 4) ∈ J :=
      two_mem_of_ne_zero_zmod4 hjJ (mt mem_zeroIdealZMod4_iff.mpr hjI)
    have h2K : (2 : ZMod 4) ∈ K :=
      two_mem_of_ne_zero_zmod4 hkK (mt mem_zeroIdealZMod4_iff.mpr hkI)
    have h2 : (2 : ZMod 4) ∈ zeroIdealZMod4 := hJK (mem_inf_iff.mpr ⟨h2J, h2K⟩)
    rw [mem_zeroIdealZMod4_iff] at h2
    exact absurd h2 (by decide)

private def ptZeroZMod4 : TerminalSpace (ZMod 4) where
  asIdeal := zeroIdealZMod4
  isStronglyIrreducible := isStronglyIrreducibleIdeal_zeroIdealZMod4

private theorem not_ptZeroZMod4_mem_idealHull_radical :
    ptZeroZMod4 ∉ idealHull (idealRadical zeroIdealZMod4) := by
  intro hmem
  rw [mem_idealHull_iff] at hmem
  have h2rad : (2 : ZMod 4) ∈ idealRadical zeroIdealZMod4 := by
    refine mem_idealRadical_iff.mpr ⟨2, Nat.zero_lt_two, ?_⟩
    rw [mem_zeroIdealZMod4_iff]
    decide
  have h2zero : (2 : ZMod 4) ∈ zeroIdealZMod4 := hmem h2rad
  rw [mem_zeroIdealZMod4_iff] at h2zero
  exact absurd h2zero (by decide)

/-- Explicit witness on `ZMod 4` showing that radical hulls reverse inclusion: for
`S = {(0 : ZMod 4)}`, the strongly irreducible ideal `⟨0⟩` lies in `hull S` and
`idealHull (SemigroupIdeal.closure S)`, but not in
`idealHull (idealRadical (SemigroupIdeal.closure S))` because `2^2 = 0 ∈ ⟨0⟩`. -/
theorem erratum_lemma2_3_5_zmod4_witness :
    ∃ S : Set (ZMod 4), S.Nonempty ∧
      ¬ (idealHull (SemigroupIdeal.closure S) ⊆
          idealHull (idealRadical (SemigroupIdeal.closure S))) ∧
      ¬ (hull S ⊆ idealHull (idealRadical (SemigroupIdeal.closure S))) := by
  refine ⟨{(0 : ZMod 4)}, ⟨0, rfl⟩, ?_, ?_⟩
  · intro hsub
    exact not_ptZeroZMod4_mem_idealHull_radical (hsub (mem_idealHull_iff.mpr le_rfl))
  · intro hsub
    rw [← idealHull_closure_eq] at hsub
    exact not_ptZeroZMod4_mem_idealHull_radical (hsub (mem_idealHull_iff.mpr le_rfl))

/-- Counterexample showing that `idealHull (SemigroupIdeal.closure S)` is not contained in
`idealHull (idealRadical (SemigroupIdeal.closure S))` in general (the valid inclusion is the
reverse direction). -/
theorem erratum_lemma2_3_5_false :
    ¬ ∀ (M : Type) [CommMonoid M] (S : Set M), S.Nonempty →
      idealHull (SemigroupIdeal.closure S) ⊆
        idealHull (idealRadical (SemigroupIdeal.closure S)) := by
  intro h
  obtain ⟨S, hS, hnot, _⟩ := erratum_lemma2_3_5_zmod4_witness
  exact hnot (h (ZMod 4) S hS)

/-- Counterexample showing that `hull S` is not contained in
`idealHull (idealRadical (SemigroupIdeal.closure S))` in general. -/
theorem erratum_lemma2_3_5_hull_false :
    ¬ ∀ (M : Type) [CommMonoid M] (S : Set M), S.Nonempty →
      hull S ⊆ idealHull (idealRadical (SemigroupIdeal.closure S)) := by
  intro h
  obtain ⟨S, hS, _, hnot⟩ := erratum_lemma2_3_5_zmod4_witness
  exact hnot (h (ZMod 4) S hS)

end ErratumLemma235

/-! ### Erratum 5: Proposition 2.12 literal swapped statements (lines 250--258) -/

section ErratumProp212

/-- Counterexample on `ZMod 6` refuting the swapped density equivalence
`Dense (maxSubspace M) ↔ pRadical M = sRadical M`: `pRadical (ZMod 6) = ⊥ = sRadical (ZMod 6)`,
whereas `maxSubspace (ZMod 6)` is not dense in `TerminalSpace (ZMod 6)`. -/
theorem erratum_prop2_12_part1_false :
    ¬ ∀ (M : Type) [CommMonoid M], Dense (maxSubspace M) ↔ pRadical M = sRadical M := by
  intro h
  have hrad : pRadical (ZMod 6) = sRadical (ZMod 6) := by
    rw [pRadical_eq_bot, sRadical_eq_bot]
  have hdense := (h (ZMod 6)).mpr hrad
  exact (not_dense_maxSubspace_of_exists_not_isUnit ⟨(2 : ZMod 6), not_isUnit_two_zmod6⟩)
    hdense

/-- Counterexample on `ZMod 6` refuting the swapped density equivalence
`Dense (primeSubspace M) ↔ mRadical M = sRadical M`: `primeSubspace (ZMod 6)` is dense in
`TerminalSpace (ZMod 6)`, whereas `(2 : ZMod 6) ∈ mRadical (ZMod 6)` and
`(2 : ZMod 6) ∉ sRadical (ZMod 6) = ⊥`. -/
theorem erratum_prop2_12_part2_false :
    ¬ ∀ (M : Type) [CommMonoid M], Dense (primeSubspace M) ↔ mRadical M = sRadical M := by
  intro h
  have hrad := (h (ZMod 6)).mp (dense_primeSubspace (ZMod 6))
  rw [mRadical_eq_nonunitsIdeal, sRadical_eq_bot] at hrad
  have h2 : (2 : ZMod 6) ∈ (⊥ : SemigroupIdeal (ZMod 6)) := by
    rw [← hrad, mem_nonunitsIdeal_iff]
    exact not_isUnit_two_zmod6
  exact h2

end ErratumProp212

end Papers.arxiv_2304_11746
