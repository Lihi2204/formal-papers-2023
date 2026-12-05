module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Demirhan, Jacob Miller, Yixu Qiu,
   Thomas J. Tucker, Zheng Zhu, "Transitive and non-transitive subgroups of permutation groups",
   arXiv:2311.11497 (v1), https://arxiv.org/abs/2311.11497v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

import PaperLib.GroupTheory.Perm.PrimeDegree.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Papers.arxiv_2311_11497.Existence
import Papers.arxiv_2311_11497.PrimeDegreeSubgroups
import Papers.arxiv_2311_11497.WreathEmbedding
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# Main Non-Existence Theorem and Subdirect Product Index Lemmas

This module formalizes Section 5 and Theorem 1.2 of Arda Demirhan,
Jacob Miller, Yixu Qiu, Thomas J. Tucker, and Zheng Zhu, *"Transitive and non-transitive subgroups
of permutation groups"* (`arXiv:2311.11497v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_11497.truncKer`, `Papers.arxiv_2311_11497.truncFactor`, and
  `Papers.arxiv_2311_11497.exists_normal_truncFactor_index_eq`: sequential kernel subfactors
  $H_i = \pi_i(A \cap \bigcap_{j > i} \ker(\pi_j))$ and the repaired product-of-indices
  decomposition $[A : B] = \prod_{i=0}^{n-1} [H_i : M_i]$ for normal subgroups $B \trianglelefteq A$
  of subgroups $A \le \prod_{i=0}^{n-1} G_i$.
- `Papers.arxiv_2311_11497.dvd_index_of_normal_of_dvd_index_pi`: for primes $p < q$ with
  $p \nmid q - 1$, if $A \le (\mathrm{Sym}(\mathrm{Fin}\,q))^n$ has transitive coordinate
  projections $\pi_i(A)$ and $B \trianglelefteq A$ satisfies $p \mid [A : B]$, then
  $q \mid [A : B]$.
- `Papers.arxiv_2311_11497.not_exists_normal_transitive_nonTransitive_quotientEquiv`:
  for primes $p < q$ with $p \nmid q - 1$, no subgroup $G \le \mathrm{Sym}(\mathrm{Fin}\,(p q))$
  admits normal subgroups $N_1, N_2 \trianglelefteq G$ with $N_1$ transitive on
  $\mathrm{Fin}\,(p q)$, $N_2$ non-transitive on $\mathrm{Fin}\,(p q)$, and
  $G / N_1 \simeq^* G / N_2$.
- `Papers.arxiv_2311_11497.dvd_index_pi_witness` and
  `Papers.arxiv_2311_11497.exists_normal_transitive_nonTransitive_quotientEquiv_of_dvd_sub_one`:
  intended-domain instantiation of Lemma 5.2 at $p = 3 < q = 5$, $n = 2$, and sharpness witness
  for Theorem 1.2 at $p = 2 < q = 3$ ($2 \mid 3 - 1$).

## Source correspondence

- Lemma 5.1:
  `Papers.arxiv_2311_11497.exists_normal_truncFactor_index_eq`.
- Lemma 5.2:
  `Papers.arxiv_2311_11497.dvd_index_of_normal_of_dvd_index_pi` and
  `Papers.arxiv_2311_11497.dvd_index_pi_witness`.
- Theorem 1.2 (`\label{main-thm}`, proved in Section 5):
  `Papers.arxiv_2311_11497.not_exists_normal_transitive_nonTransitive_quotientEquiv` and
  `Papers.arxiv_2311_11497.exists_normal_transitive_nonTransitive_quotientEquiv_of_dvd_sub_one`.

## Formalization Notes

In `arXiv:2311.11497v1`, Lemma 5.1 states that $[A : B] =
\prod_{i=1}^n [\pi_i(A) : M_i]$ for normal subgroups $M_i \trianglelefteq \pi_i(A)$ of the full
coordinate projections $\pi_i(A)$, which fails for subdirect products (see
`Papers.arxiv_2311_11497.counterexample_product_index_projections`). The inductive proof of
Lemma 5.1 yields normal subgroups $M_i$ of the sequential kernel subfactors
`Papers.arxiv_2311_11497.truncFactor` (formalized in
`Papers.arxiv_2311_11497.exists_normal_truncFactor_index_eq`), while Lemma 5.2
holds unconditionally for arbitrary subgroups of $(\mathrm{Sym}(\mathrm{Fin}\,q))^n$ with
transitive projections (`Papers.arxiv_2311_11497.dvd_index_of_normal_of_dvd_index_pi`).
-/

@[expose] public section

namespace Papers.arxiv_2311_11497

/-! ### Sequential Kernel Subfactors and Product-of-Indices Decomposition -/

/-- Sequential kernel `A ∩ ⋂_{j > i} ker(π_j)` for a subgroup `A` of a finite direct product
`∀ i : Fin n, G i`. -/
def truncKer {n : ℕ} {G : Fin n → Type*} [∀ i, Group (G i)]
    (A : Subgroup (∀ i, G i)) (i : Fin n) : Subgroup A where
  carrier := {a : A | ∀ j : Fin n, i.1 < j.1 → a.1 j = 1}
  one_mem' _ _ := rfl
  mul_mem' ha hb j hj := by rw [Subgroup.coe_mul, Pi.mul_apply, ha j hj, hb j hj, mul_one]
  inv_mem' ha j hj := by rw [Subgroup.coe_inv, Pi.inv_apply, ha j hj, inv_one]

/-- Sequential subquotient factor `π_i(A ∩ ⋂_{j > i} ker(π_j))` inside `G i`. -/
def truncFactor {n : ℕ} (G : Fin n → Type*) [∀ i, Group (G i)]
    (A : Subgroup (∀ i, G i)) (i : Fin n) : Subgroup (G i) :=
  (truncKer A i).map ((Pi.evalMonoidHom G i).comp A.subtype)

/-- Each sequential subquotient factor `truncFactor G A i` is contained in the $i$-th coordinate
projection `A.map (Pi.evalMonoidHom G i)`. -/
theorem truncFactor_le_map {n : ℕ} (G : Fin n → Type*) [∀ i, Group (G i)]
    (A : Subgroup (∀ i, G i)) (i : Fin n) :
    truncFactor G A i ≤ A.map (Pi.evalMonoidHom G i) := by
  rintro g ⟨a, _, rfl⟩
  exact ⟨a.1, a.2, rfl⟩

private lemma index_eq_index_ker_mul_index_map {A Q : Type*} [Group A] [Group Q]
    (f : A →* Q) (B : Subgroup A) [B.Normal] :
    B.index = (B.subgroupOf f.ker).index * (B.map f.rangeRestrict).index := by
  have h1 : B.relIndex (B ⊔ f.ker) * (B ⊔ f.ker).index = B.index :=
    Subgroup.relIndex_mul_index le_sup_left
  have h2 : B.relIndex (B ⊔ f.ker) = (B.subgroupOf f.ker).index :=
    Subgroup.relIndex_sup_left (K := B) (H := f.ker)
  have h3 : (B.map f.rangeRestrict).index = (B ⊔ f.ker).index := by
    rw [Subgroup.index_map, f.rangeRestrict.range_eq_top_of_surjective f.rangeRestrict_surjective,
      Subgroup.index_top, mul_one, f.ker_rangeRestrict]
  rw [← h1, h2, h3]

/-- For any subgroup `A ≤ ∀ i : Fin n, G i` and any normal subgroup `B ⊴ A`, there exist normal
subgroups `M i ⊴ truncFactor G A i` of the sequential kernel subfactors such that
`B.index = ∏ i : Fin n, (M i).index`. -/
theorem exists_normal_truncFactor_index_eq :
    ∀ (n : ℕ) (G : Fin n → Type*) [∀ i, Group (G i)]
      (A : Subgroup (∀ i, G i)) (B : Subgroup A) [B.Normal],
      ∃ M : ∀ i : Fin n, Subgroup (truncFactor G A i),
        (∀ i : Fin n, (M i).Normal) ∧ B.index = ∏ i : Fin n, (M i).index
  | 0, G, _, A, B, _ => by
    have hsub : Subsingleton A := ⟨fun a b ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    rw [Fin.prod_univ_zero, Subgroup.index_eq_one]
    exact eq_top_iff.mpr fun a _ ↦ Subsingleton.elim a 1 ▸ B.one_mem
  | n + 1, G, _, A, B, hB => by
    let i₀ : Fin (n + 1) := Fin.last n
    let π₀ : A →* G i₀ := (Pi.evalMonoidHom G i₀).comp A.subtype
    let lastHom : A →* truncFactor G A i₀ :=
      { toFun := fun a ↦
          ⟨π₀ a, ⟨a, fun j hj ↦ absurd hj (by have := j.2; simp [i₀, Fin.last]; omega), rfl⟩⟩
        map_one' := by ext; simp
        map_mul' := fun x y ↦ by ext; simp }
    have hlast_surj : Function.Surjective lastHom := fun ⟨_, a, _, ha⟩ ↦ ⟨a, Subtype.ext ha⟩
    have hlast_ker : lastHom.ker = π₀.ker := by
      ext a
      simp [lastHom, Subtype.ext_iff]
    let K : Subgroup A := lastHom.ker
    have hK_norm : K.Normal := lastHom.normal_ker
    let G' : Fin n → Type _ := fun j ↦ G (Fin.castSucc j)
    let φ : K →* (∀ j : Fin n, G' j) :=
      { toFun := fun k j ↦ k.1.1 (Fin.castSucc j)
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      intro k hk
      apply Subtype.ext
      apply Subtype.ext
      funext i
      by_cases hi : i.1 < n
      · have hij : Fin.castSucc ⟨i.1, hi⟩ = i := Fin.ext rfl
        rw [← hij]
        exact congrFun hk ⟨i.1, hi⟩
      · have hilast : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
        rw [hilast]
        have hk2 : k.1 ∈ π₀.ker := hlast_ker ▸ k.2
        exact hk2
    let eK : K ≃* φ.range := MonoidHom.ofInjective hφ_inj
    let A' : Subgroup (∀ j : Fin n, G' j) := φ.range
    let B' : Subgroup A' := (B.subgroupOf K).map eK.toMonoidHom
    have hB'_norm : B'.Normal := Subgroup.Normal.map inferInstance eK.toMonoidHom eK.surjective
    obtain ⟨M', hM'_norm, hB'_prod⟩ := exists_normal_truncFactor_index_eq n G' A' B'
    have hfactor_eq : ∀ j : Fin n, truncFactor G' A' j = truncFactor G A (Fin.castSucc j) := by
      intro j
      ext g
      constructor
      · rintro ⟨⟨_, k, rfl⟩, hk_trunc, rfl⟩
        refine ⟨k.1, fun i hi ↦ ?_, rfl⟩
        by_cases hin : i.1 < n
        · have hij : Fin.castSucc ⟨i.1, hin⟩ = i := Fin.ext rfl
          rw [← hij]
          exact hk_trunc ⟨i.1, hin⟩ hi
        · have hilast : i = Fin.last n := Fin.ext (by have := i.2; simp [Fin.last]; omega)
          rw [hilast]
          have hk2 : k.1 ∈ π₀.ker := hlast_ker ▸ k.2
          exact hk2
      · rintro ⟨a, ha_trunc, rfl⟩
        have haK : a ∈ K := by
          change a ∈ lastHom.ker
          rw [hlast_ker]
          exact ha_trunc (Fin.last n) (by simp [Fin.last])
        exact ⟨⟨φ ⟨a, haK⟩, ⟨⟨a, haK⟩, rfl⟩⟩, fun j' hj' ↦ ha_trunc (Fin.castSucc j') hj', rfl⟩
    let eF : ∀ j : Fin n, truncFactor G' A' j ≃* truncFactor G A (Fin.castSucc j) :=
      fun j ↦ MulEquiv.subgroupCongr (hfactor_eq j)
    let M : ∀ i : Fin (n + 1), Subgroup (truncFactor G A i) :=
      Fin.snoc (fun j : Fin n ↦ (M' j).map (eF j).toMonoidHom) (B.map lastHom)
    refine ⟨M, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [M, Fin.snoc_last]
        exact Subgroup.Normal.map hB lastHom hlast_surj
      · simp only [M, Fin.snoc_castSucc]
        exact Subgroup.Normal.map (hM'_norm j) (eF j).toMonoidHom (eF j).surjective
    · rw [Fin.prod_univ_castSucc]
      have hcast : ∀ j : Fin n, (M (Fin.castSucc j)).index = (M' j).index := fun j ↦ by
        simp only [M, Fin.snoc_castSucc]
        exact Subgroup.index_map_equiv (M' j) (eF j)
      simp_rw [hcast, ← hB'_prod]
      have hlast_idx : (M (Fin.last n)).index = (B.map lastHom.rangeRestrict).index := by
        simp only [M, Fin.snoc_last]
        have htop : lastHom.range = ⊤ := lastHom.range_eq_top_of_surjective hlast_surj
        let eTop : lastHom.range ≃* truncFactor G A i₀ :=
          (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
        have hmap_eq : B.map lastHom = (B.map lastHom.rangeRestrict).map eTop.toMonoidHom := by
          ext y
          simp only [Subgroup.mem_map, eTop, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
            MulEquiv.subgroupCongr_apply, Subgroup.topEquiv_apply]
          exact ⟨fun ⟨b, hb, hby⟩ ↦ ⟨⟨lastHom b, b, rfl⟩, ⟨b, hb, rfl⟩, hby⟩,
            fun ⟨_, ⟨b, hb, rfl⟩, hby⟩ ↦ ⟨b, hb, hby⟩⟩
        change (B.map lastHom).index = (B.map lastHom.rangeRestrict).index
        rw [hmap_eq]
        exact Subgroup.index_map_equiv (B.map lastHom.rangeRestrict) eTop
      have hB'_idx : B'.index = (B.subgroupOf K).index :=
        Subgroup.index_map_equiv (B.subgroupOf K) eK
      rw [hlast_idx, hB'_idx]
      exact index_eq_index_ker_mul_index_map lastHom B

/-! ### Prime-Degree Subdirect Product Index Divisibility -/

private lemma isPretransitive_of_le {G : Type*} [Group G] {X : Type*} [MulAction G X]
    {H K : Subgroup G} (hHK : H ≤ K) (hH : MulAction.IsPretransitive H X) :
    MulAction.IsPretransitive K X := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨⟨h, hh⟩, hxy⟩ := hH.exists_smul_eq x y
  exact ⟨⟨h, hHK hh⟩, hxy⟩

private lemma not_q_sq_dvd_perm_fin {q N : ℕ} (hq : q.Prime) (hq2 : q * q ∣ N)
    (hN : N ∣ Nat.card (Equiv.Perm (Fin q))) : False := by
  have hfac : Nat.card (Equiv.Perm (Fin q)) = Nat.factorial q := by
    rw [Nat.card_perm, Nat.card_fin]
  have hN' : N ∣ q * Nat.factorial (q - 1) := by
    rwa [hfac, ← Nat.mul_factorial_pred hq.ne_zero] at hN
  have hmul : q * q ∣ q * Nat.factorial (q - 1) := hq2.trans hN'
  have hpred : q ∣ Nat.factorial (q - 1) := (Nat.mul_dvd_mul_iff_left hq.pos).mp hmul
  have hle : q ≤ q - 1 := (Nat.Prime.dvd_factorial hq).mp hpred
  have hpos : 0 < q := hq.pos
  omega

/-- Let $p < q$ be primes with $p \nmid q - 1$. If $A \le (\mathrm{Sym}(\mathrm{Fin}\,q))^n$ is a
subgroup whose $i$-th coordinate projection $\pi_i(A)$ acts transitively on $\mathrm{Fin}\,q$ for
every $i \in \mathrm{Fin}\,n$, and $B \trianglelefteq A$ is a normal subgroup with
$p \mid [A : B]$, then $q \mid [A : B]$. -/
theorem dvd_index_of_normal_of_dvd_index_pi {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpq_ndvd : ¬ p ∣ q - 1) :
    ∀ (n : ℕ) (A : Subgroup (Fin n → Equiv.Perm (Fin q)))
      (_ : ∀ i : Fin n, MulAction.IsPretransitive (A.map (Pi.evalMonoidHom _ i)) (Fin q))
      (B : Subgroup A) [B.Normal] (_ : p ∣ B.index),
      q ∣ B.index
  | 0, A, _, B, _, hpB => by
    have hsub : Subsingleton A := ⟨fun a b ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    have h1 : B.index = 1 := by
      rw [Subgroup.index_eq_one]
      exact eq_top_iff.mpr fun a _ ↦ Subsingleton.elim a 1 ▸ B.one_mem
    rw [h1] at hpB
    exact absurd hpB hp.not_dvd_one
  | m + 1, A, hA, B, hB, hpB => by
    let i₀ : Fin (m + 1) := Fin.last m
    let π₀ : A →* Equiv.Perm (Fin q) := (Pi.evalMonoidHom _ i₀).comp A.subtype
    let K : Subgroup A := π₀.ker
    have hK_norm : K.Normal := π₀.normal_ker
    let π_cast : Fin m → A →* Equiv.Perm (Fin q) :=
      fun j ↦ (Pi.evalMonoidHom _ (Fin.castSucc j)).comp A.subtype
    have hπ₀_range : π₀.range = A.map (Pi.evalMonoidHom _ i₀) := by
      ext τ
      simp [π₀]
    have hπ₀_trans : MulAction.IsPretransitive π₀.range (Fin q) := by
      rw [hπ₀_range]
      exact hA i₀
    by_cases hex : ∃ j₀ : Fin m, K.map (π_cast j₀) = ⊥
    · obtain ⟨j₀, hj₀⟩ := hex
      let L : Subgroup A := (π_cast j₀).ker
      have hL_norm : L.Normal := (π_cast j₀).normal_ker
      have hKL : K ≤ L := by
        intro k hk
        have hmem : π_cast j₀ k ∈ K.map (π_cast j₀) := Subgroup.mem_map_of_mem _ hk
        rw [hj₀, Subgroup.mem_bot] at hmem
        exact hmem
      have hL_map : L.map π₀.rangeRestrict = ⊥ := by
        by_contra hne
        have hL_map_norm : (L.map π₀.rangeRestrict).Normal :=
          Subgroup.Normal.map hL_norm π₀.rangeRestrict π₀.rangeRestrict_surjective
        have hq_fact : Fact q.Prime := ⟨hq⟩
        have hL_trans : MulAction.IsPretransitive (L.map π₀.rangeRestrict) (Fin q) :=
          Equiv.Perm.isPretransitive_of_normal_of_ne_bot_of_prime_card
            (Nat.card_fin q) π₀.range hπ₀_trans (L.map π₀.rangeRestrict) hne
        have hq_Lmap : q ∣ Nat.card (L.map π₀.rangeRestrict) := by
          have h := TauCeti.natCard_dvd_natCard_of_isPretransitive
            (X := Fin q) (L.map π₀.rangeRestrict)
          rwa [Nat.card_fin] at h
        have hπ_cast_range : (π_cast j₀).range = A.map (Pi.evalMonoidHom _ (Fin.castSucc j₀)) := by
          ext τ
          simp [π_cast]
        have hq_cast : q ∣ Nat.card (π_cast j₀).range := by
          have htrans_j₀ : MulAction.IsPretransitive (π_cast j₀).range (Fin q) := by
            rw [hπ_cast_range]
            exact hA (Fin.castSucc j₀)
          have h := TauCeti.natCard_dvd_natCard_of_isPretransitive (X := Fin q) (π_cast j₀).range
          rwa [Nat.card_fin] at h
        let φL : L →* π₀.range := π₀.rangeRestrict.comp L.subtype
        have hφL_ker : φL.ker = K.subgroupOf L := by
          ext ⟨x, hx⟩
          change π₀.rangeRestrict x = 1 ↔ x ∈ K
          exact Subtype.ext_iff
        have hφL_range : φL.range = L.map π₀.rangeRestrict := by
          ext y
          simp [φL]
        have hcard_L : Nat.card L = Nat.card K * Nat.card (L.map π₀.rangeRestrict) := by
          have h := Subgroup.card_ker_mul_card_range φL
          rw [hφL_ker, hφL_range,
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKL).toEquiv] at h
          exact h.symm
        have hcard_A1 : Nat.card A = Nat.card K * Nat.card π₀.range :=
          (Subgroup.card_ker_mul_card_range π₀).symm
        have hcard_A2 : Nat.card A = Nat.card L * Nat.card (π_cast j₀).range :=
          (Subgroup.card_ker_mul_card_range (π_cast j₀)).symm
        have hcard_π₀ :
            Nat.card π₀.range = Nat.card (L.map π₀.rangeRestrict) * Nat.card (π_cast j₀).range := by
          have hmul :
              Nat.card K * Nat.card π₀.range =
                Nat.card K * (Nat.card (L.map π₀.rangeRestrict) * Nat.card (π_cast j₀).range) := by
            calc Nat.card K * Nat.card π₀.range
              _ = Nat.card A := hcard_A1.symm
              _ = Nat.card L * Nat.card (π_cast j₀).range := hcard_A2
              _ = (Nat.card K * Nat.card (L.map π₀.rangeRestrict)) * Nat.card (π_cast j₀).range :=
                  by rw [hcard_L]
              _ = Nat.card K * (Nat.card (L.map π₀.rangeRestrict) * Nat.card (π_cast j₀).range) :=
                  mul_assoc _ _ _
          exact Nat.mul_left_cancel Nat.card_pos hmul
        have hq2_π₀ : q * q ∣ Nat.card π₀.range := by
          rw [hcard_π₀]
          exact mul_dvd_mul hq_Lmap hq_cast
        exact not_q_sq_dvd_perm_fin hq hq2_π₀ (Subgroup.card_subgroup_dvd_card π₀.range)
      have hLK : L ≤ K := by
        intro x hx
        have hmem : π₀.rangeRestrict x ∈ L.map π₀.rangeRestrict := Subgroup.mem_map_of_mem _ hx
        rw [hL_map, Subgroup.mem_bot] at hmem
        exact congrArg Subtype.val hmem
      let drop : A →* (Fin m → Equiv.Perm (Fin q)) :=
        { toFun := fun a j ↦ a.1 (Fin.castSucc j)
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hdrop_inj : Function.Injective drop := by
        rw [injective_iff_map_eq_one]
        intro a ha
        have haL : a ∈ L := congrFun ha j₀
        have haK : a ∈ K := hLK haL
        apply Subtype.ext
        funext i
        by_cases hi : i.1 < m
        · have hij : Fin.castSucc ⟨i.1, hi⟩ = i := Fin.ext rfl
          rw [← hij]
          exact congrFun ha ⟨i.1, hi⟩
        · have hilast : i = Fin.last m := Fin.ext (by have := i.2; simp [Fin.last]; omega)
          rw [hilast]
          exact haK
      let eA : A ≃* drop.range := MonoidHom.ofInjective hdrop_inj
      let A' : Subgroup (Fin m → Equiv.Perm (Fin q)) := drop.range
      let B' : Subgroup A' := B.map eA.toMonoidHom
      have hB'_norm : B'.Normal := Subgroup.Normal.map hB eA.toMonoidHom eA.surjective
      have hA'_trans :
          ∀ j : Fin m, MulAction.IsPretransitive (A'.map (Pi.evalMonoidHom _ j)) (Fin q) := by
        intro j
        have heq : A'.map (Pi.evalMonoidHom _ j) = A.map (Pi.evalMonoidHom _ (Fin.castSucc j)) := by
          ext τ
          simp [A', drop]
        rw [heq]
        exact hA (Fin.castSucc j)
      have hB'_idx : B'.index = B.index := Subgroup.index_map_equiv B eA
      have hpB' : p ∣ B'.index := hB'_idx.symm ▸ hpB
      have hqB' : q ∣ B'.index :=
        dvd_index_of_normal_of_dvd_index_pi hp hq hpq hpq_ndvd m A' hA'_trans B' hpB'
      exact hB'_idx ▸ hqB'
    · push Not at hex
      have hsplit : B.index = (B.subgroupOf K).index * (B.map π₀.rangeRestrict).index :=
        index_eq_index_ker_mul_index_map π₀ B
      rw [hsplit] at hpB ⊢
      rcases hp.dvd_mul.mp hpB with hpK | hpMap
      · let dropK : K →* (Fin m → Equiv.Perm (Fin q)) :=
          { toFun := fun k j ↦ k.1.1 (Fin.castSucc j)
            map_one' := rfl
            map_mul' := fun _ _ ↦ rfl }
        have hdropK_inj : Function.Injective dropK := by
          rw [injective_iff_map_eq_one]
          intro k hk
          apply Subtype.ext
          apply Subtype.ext
          funext i
          by_cases hi : i.1 < m
          · have hij : Fin.castSucc ⟨i.1, hi⟩ = i := Fin.ext rfl
            rw [← hij]
            exact congrFun hk ⟨i.1, hi⟩
          · have hilast : i = Fin.last m := Fin.ext (by have := i.2; simp [Fin.last]; omega)
            rw [hilast]
            exact k.2
        let eK : K ≃* dropK.range := MonoidHom.ofInjective hdropK_inj
        let A' : Subgroup (Fin m → Equiv.Perm (Fin q)) := dropK.range
        let B' : Subgroup A' := (B.subgroupOf K).map eK.toMonoidHom
        have hB'_norm : B'.Normal :=
          Subgroup.Normal.map inferInstance eK.toMonoidHom eK.surjective
        have hA'_trans :
            ∀ j : Fin m, MulAction.IsPretransitive (A'.map (Pi.evalMonoidHom _ j)) (Fin q) := by
          intro j
          have heq : A'.map (Pi.evalMonoidHom _ j) = K.map (π_cast j) := by
            ext τ
            simp [A', dropK, π_cast]
          rw [heq]
          let fj : A →* A.map (Pi.evalMonoidHom _ (Fin.castSucc j)) :=
            (π_cast j).codRestrict (A.map (Pi.evalMonoidHom _ (Fin.castSucc j)))
              fun a ↦ ⟨a.1, a.2, rfl⟩
          have hfj_surj : Function.Surjective fj := by
            rintro ⟨τ, a, ha, rfl⟩
            exact ⟨⟨a, ha⟩, rfl⟩
          have hK_sub_norm : (K.map fj).Normal := Subgroup.Normal.map hK_norm fj hfj_surj
          have hK_sub_ne : K.map fj ≠ ⊥ := by
            intro hbot
            apply hex j
            rw [eq_bot_iff]
            intro τ hτ
            obtain ⟨k, hk, rfl⟩ := hτ
            have hmem : fj k ∈ K.map fj := Subgroup.mem_map_of_mem fj hk
            rw [hbot, Subgroup.mem_bot] at hmem
            exact congrArg Subtype.val hmem
          have hq_fact : Fact q.Prime := ⟨hq⟩
          have htrans_sub : MulAction.IsPretransitive (K.map fj) (Fin q) :=
            Equiv.Perm.isPretransitive_of_normal_of_ne_bot_of_prime_card (Nat.card_fin q)
              (A.map (Pi.evalMonoidHom _ (Fin.castSucc j))) (hA (Fin.castSucc j))
              (K.map fj) hK_sub_ne
          refine ⟨fun x y ↦ ?_⟩
          obtain ⟨⟨⟨τ, hτ_map⟩, hτ_mem⟩, hxy⟩ := htrans_sub.exists_smul_eq x y
          obtain ⟨k, hk, hfk⟩ := hτ_mem
          have hτ_eq : π_cast j k = τ := congrArg Subtype.val hfk
          exact ⟨⟨τ, ⟨k, hk, hτ_eq⟩⟩, hxy⟩
        have hB'_idx : B'.index = (B.subgroupOf K).index :=
          Subgroup.index_map_equiv (B.subgroupOf K) eK
        have hpB' : p ∣ B'.index := hB'_idx.symm ▸ hpK
        have hqB' : q ∣ B'.index :=
          dvd_index_of_normal_of_dvd_index_pi hp hq hpq hpq_ndvd m A' hA'_trans B' hpB'
        exact dvd_mul_of_dvd_left (hB'_idx ▸ hqB') _
      · have hMap_norm : (B.map π₀.rangeRestrict).Normal :=
          Subgroup.Normal.map hB π₀.rangeRestrict π₀.rangeRestrict_surjective
        have hqMap : q ∣ (B.map π₀.rangeRestrict).index :=
          dvd_index_of_normal_of_dvd_index_of_lt_prime hp hq hpq hpq_ndvd
            π₀.range hπ₀_trans (B.map π₀.rangeRestrict) hpMap
        exact dvd_mul_of_dvd_right hqMap _

/-! ### Main Non-Existence Theorem -/

/-- Let $p < q$ be primes such that $p \nmid q - 1$. Then there exists no subgroup
$G \le \mathrm{Sym}(\mathrm{Fin}\,(p q))$ containing normal subgroups
$N_1, N_2 \trianglelefteq G$ such that $N_1$ acts transitively on $\mathrm{Fin}\,(p q)$,
$N_2$ does not act transitively on $\mathrm{Fin}\,(p q)$, and $G / N_1 \simeq^* G / N_2$. -/
theorem not_exists_normal_transitive_nonTransitive_quotientEquiv
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hpq_ndvd : ¬ p ∣ q - 1)
    (G : Subgroup (Equiv.Perm (Fin (p * q)))) (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal]
    (hN₁ : MulAction.IsPretransitive N₁ (Fin (p * q)))
    (hN₂ : ¬ MulAction.IsPretransitive N₂ (Fin (p * q)))
    (hquot : Nonempty ((↥G ⧸ N₁) ≃* (↥G ⧸ N₂))) :
    False := by
  have hG : MulAction.IsPretransitive G (Fin (p * q)) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨n, hn⟩ := hN₁.exists_smul_eq x y
    exact ⟨n.1, hn⟩
  obtain ⟨eQuot⟩ := hquot
  have hidx_eq : N₁.index = N₂.index := by
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
    exact Nat.card_congr eQuot.toEquiv
  have hcard_eq : Nat.card N₁ = Nat.card N₂ := by
    have h1 := N₁.card_mul_index
    have h2 := N₂.card_mul_index
    rw [hidx_eq] at h1
    exact Nat.mul_right_cancel Nat.card_pos (h1.trans h2.symm)
  obtain ⟨θ, hθ_inj, hθN₁_trans, hθN₂_ker, hθN₂_block⟩ :=
    exists_wreath_embedding_of_normal_nonTransitive hp hq hpq G hG N₁ N₂ hN₁ hN₂ hcard_eq
  let topHom : G →* Equiv.Perm (Fin p) := (wreathTopProj p q).comp θ
  let M₂ : Subgroup G := topHom.ker
  have hM₂_norm : M₂.Normal := topHom.normal_ker
  have hN₂M₂ : N₂ ≤ M₂ := by
    intro n hn
    have hmem : θ n ∈ (wreathTopProj p q).ker := hθN₂_ker (Subgroup.mem_map_of_mem θ hn)
    exact hmem
  let q₂ : (↥G ⧸ N₂) →* (↥G ⧸ M₂) := QuotientGroup.map N₂ M₂ (MonoidHom.id G) hN₂M₂
  have hq₂_surj : Function.Surjective q₂ :=
    QuotientGroup.map_surjective_of_surjective N₂ M₂ (MonoidHom.id G)
      (QuotientGroup.mk'_surjective M₂) hN₂M₂
  let φ₁ : G →* (↥G ⧸ M₂) :=
    q₂.comp (eQuot.toMonoidHom.comp (QuotientGroup.mk' N₁))
  have hφ₁_surj : Function.Surjective φ₁ :=
    hq₂_surj.comp (eQuot.surjective.comp (QuotientGroup.mk'_surjective N₁))
  let M₁ : Subgroup G := φ₁.ker
  have hM₁_norm : M₁.Normal := φ₁.normal_ker
  have hN₁M₁ : N₁ ≤ M₁ := by
    intro n hn
    change q₂ (eQuot ((QuotientGroup.mk' N₁) n)) = 1
    have hmk : (QuotientGroup.mk' N₁) n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [hmk, map_one, map_one]
  have hM_idx : M₁.index = M₂.index := by
    rw [Subgroup.index_ker φ₁, φ₁.range_eq_top_of_surjective hφ₁_surj, Subgroup.card_top,
      Subgroup.index_eq_card]
  have hM_card : Nat.card M₁ = Nat.card M₂ := by
    have h1 := M₁.card_mul_index
    have h2 := M₂.card_mul_index
    rw [hM_idx] at h1
    exact Nat.mul_right_cancel Nat.card_pos (h1.trans h2.symm)
  let I : Subgroup G := M₁ ⊓ M₂
  have hI_norm₁ : (I.subgroupOf M₁).Normal := inferInstance
  have hI_norm₂ : (I.subgroupOf M₂).Normal := inferInstance
  have hI_idx_eq : (I.subgroupOf M₁).index = (I.subgroupOf M₂).index := by
    have h1 := (I.subgroupOf M₁).card_mul_index
    have h2 := (I.subgroupOf M₂).card_mul_index
    have hc₁ : Nat.card (I.subgroupOf M₁) = Nat.card I :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    have hc₂ : Nat.card (I.subgroupOf M₂) = Nat.card I :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
    rw [hc₁] at h1
    rw [hc₂] at h2
    exact Nat.mul_left_cancel Nat.card_pos (h1.trans (hM_card.trans h2.symm))
  let resTop : M₁ →* Equiv.Perm (Fin p) := topHom.comp M₁.subtype
  have hresTop_ker : resTop.ker = I.subgroupOf M₁ := by
    ext ⟨x, hx⟩
    change topHom x = 1 ↔ x ∈ M₁ ⊓ M₂
    exact ⟨fun h ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hresTop_range : resTop.range = M₁.map topHom := by
    ext σ
    simp [resTop]
  have hidx_card_top : (I.subgroupOf M₁).index = Nat.card (M₁.map topHom) := by
    have h := Subgroup.index_ker resTop
    rwa [hresTop_ker, hresTop_range] at h
  have htop_trans : MulAction.IsPretransitive (M₁.map topHom) (Fin p) := by
    refine ⟨fun i₁ i₂ ↦ ?_⟩
    let j₀ : Fin q := ⟨0, hq.pos⟩
    obtain ⟨⟨w, n₁, hn₁, rfl⟩, hw⟩ :=
      hθN₁_trans.exists_smul_eq (i₁, j₀) (i₂, j₀)
    have hfst : (θ n₁).right i₁ = i₂ := congrArg Prod.fst hw
    exact ⟨⟨topHom n₁, ⟨n₁, hN₁M₁ hn₁, rfl⟩⟩, hfst⟩
  have hp_dvd : p ∣ (I.subgroupOf M₂).index := by
    rw [← hI_idx_eq, hidx_card_top]
    have : Nonempty (Fin p) := ⟨⟨0, hp.pos⟩⟩
    have h := TauCeti.natCard_dvd_natCard_of_isPretransitive (X := Fin p) (M₁.map topHom)
    rwa [Nat.card_fin] at h
  have hdvd_pfac : (I.subgroupOf M₂).index ∣ Nat.factorial p := by
    rw [← hI_idx_eq, hidx_card_top]
    have hperm : Nat.card (Equiv.Perm (Fin p)) = Nat.factorial p := by
      rw [Nat.card_perm, Nat.card_fin]
    exact hperm ▸ Subgroup.card_subgroup_dvd_card (M₁.map topHom)
  let blockHom : M₂ →* (Fin p → Equiv.Perm (Fin q)) :=
    { toFun := fun m i ↦ (θ m.1).left i
      map_one' := by
        ext i x
        simp
      map_mul' := fun m₁ m₂ ↦ by
        ext i x
        have hm₁ : (θ m₁.1).right = 1 := m₁.2
        rw [Subgroup.coe_mul, map_mul, TauCeti.PermutationWreathProduct.mul_left, hm₁,
          inv_one, one_smul]
        rfl }
  have hblock_inj : Function.Injective blockHom := by
    rw [injective_iff_map_eq_one]
    intro m hm
    apply Subtype.ext
    apply hθ_inj
    rw [Subgroup.coe_one, map_one]
    apply SemidirectProduct.ext
    · funext i
      exact congrFun hm i
    · exact m.2
  let eM₂ : M₂ ≃* blockHom.range := MonoidHom.ofInjective hblock_inj
  let A₂ : Subgroup (Fin p → Equiv.Perm (Fin q)) := blockHom.range
  let B₂ : Subgroup A₂ := (I.subgroupOf M₂).map eM₂.toMonoidHom
  have hB₂_norm : B₂.Normal := Subgroup.Normal.map hI_norm₂ eM₂.toMonoidHom eM₂.surjective
  have hA₂_trans :
      ∀ i : Fin p, MulAction.IsPretransitive (A₂.map (Pi.evalMonoidHom _ i)) (Fin q) := by
    intro i
    refine isPretransitive_of_le ?_ (hθN₂_block i)
    intro τ hτ
    rw [mem_wreathBlockImage_iff] at hτ
    obtain ⟨w, ⟨n₂, hn₂, rfl⟩, _, rfl⟩ := hτ
    exact ⟨blockHom ⟨n₂, hN₂M₂ hn₂⟩, ⟨⟨n₂, hN₂M₂ hn₂⟩, rfl⟩, rfl⟩
  have hB₂_idx : B₂.index = (I.subgroupOf M₂).index :=
    Subgroup.index_map_equiv (I.subgroupOf M₂) eM₂
  have hpB₂ : p ∣ B₂.index := hB₂_idx.symm ▸ hp_dvd
  have hqB₂ : q ∣ B₂.index :=
    dvd_index_of_normal_of_dvd_index_pi hp hq hpq hpq_ndvd p A₂ hA₂_trans B₂ hpB₂
  have hq_I : q ∣ (I.subgroupOf M₂).index := hB₂_idx ▸ hqB₂
  have hle : q ≤ p := (Nat.Prime.dvd_factorial hq).mp (hq_I.trans hdvd_pfac)
  omega

/-! ### Intended-Domain and Sharpness Witnesses -/

/-- Intended-domain witness for `dvd_index_of_normal_of_dvd_index_pi`: for primes $p = 3 < q = 5$
($3 \nmid 5 - 1$), $n = 2$, $A = \top \le (\mathrm{Sym}(\mathrm{Fin}\,5))^2$, and
$B = \bot \trianglelefteq A$, all hypotheses hold simultaneously and $5 \mid [A : B]$. -/
theorem dvd_index_pi_witness :
    let A : Subgroup (Fin 2 → Equiv.Perm (Fin 5)) := ⊤
    let B : Subgroup A := ⊥
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ 3 < 5 ∧ ¬ 3 ∣ 5 - 1 ∧
      (∀ i : Fin 2, MulAction.IsPretransitive (A.map (Pi.evalMonoidHom _ i)) (Fin 5)) ∧
      B.Normal ∧ 3 ∣ B.index ∧ 5 ∣ B.index := by
  let A : Subgroup (Fin 2 → Equiv.Perm (Fin 5)) := ⊤
  let B : Subgroup A := ⊥
  have hA : ∀ i : Fin 2, MulAction.IsPretransitive (A.map (Pi.evalMonoidHom _ i)) (Fin 5) :=
    fun i ↦ ⟨fun x y ↦ ⟨⟨Equiv.swap x y, fun _ ↦ Equiv.swap x y, Subgroup.mem_top _, rfl⟩,
      Equiv.swap_apply_left x y⟩⟩
  have hB_norm : B.Normal := inferInstance
  have hB_card : Nat.card B = 1 := Nat.card_unique
  have hA_card : Nat.card A = 14400 := by
    rw [Nat.card_congr (Subgroup.topEquiv : A ≃* (Fin 2 → Equiv.Perm (Fin 5))).toEquiv,
      Nat.card_pi, Fin.prod_univ_two]
    have h5 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
      rw [Nat.card_perm, Nat.card_fin]
      decide
    change Nat.card (Equiv.Perm (Fin 5)) * Nat.card (Equiv.Perm (Fin 5)) = 14400
    rw [h5]
  have hB_idx : B.index = 14400 := by
    have hmul := Subgroup.card_mul_index B
    rw [hB_card, one_mul, hA_card] at hmul
    exact hmul
  have h3B : 3 ∣ B.index := ⟨4800, by rw [hB_idx]⟩
  have h5B : 5 ∣ B.index :=
    dvd_index_of_normal_of_dvd_index_pi Nat.prime_three Nat.prime_five
      (by decide) (by decide) 2 A hA B h3B
  exact ⟨Nat.prime_three, Nat.prime_five, by decide, by decide, hA, hB_norm, h3B, h5B⟩

/-- Sharpness witness for `not_exists_normal_transitive_nonTransitive_quotientEquiv` showing that
the condition $p \nmid q - 1$ is essential: for primes $p = 2 < q = 3$ (so $2 \mid 3 - 1$), there
exists a transitive subgroup $G \le \mathrm{Sym}(\mathrm{Fin}\,(2 \cdot 3))$ with normal subgroups
$N_1, N_2 \trianglelefteq G$ of equal quotient $G / N_1 \simeq^* G / N_2$ such that $N_1$ acts
transitively on $\mathrm{Fin}\,(2 \cdot 3)$ while $N_2$ does not. -/
theorem exists_normal_transitive_nonTransitive_quotientEquiv_of_dvd_sub_one :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ 2 < 3 ∧ 2 ∣ 3 - 1 ∧
      ∃ (G : Subgroup (Equiv.Perm (Fin (2 * 3)))) (N₁ N₂ : Subgroup G)
        (_ : N₁.Normal) (_ : N₂.Normal),
        MulAction.IsPretransitive N₁ (Fin (2 * 3)) ∧
        ¬ MulAction.IsPretransitive N₂ (Fin (2 * 3)) ∧
        Nonempty ((↥G ⧸ N₁) ≃* (↥G ⧸ N₂)) := by
  obtain ⟨G, N₁, N₂, hN₁, hN₂, _, hN₁t, hN₂nt, _, _, hquot⟩ :=
    exists_transitive_subgroup_witness_six
  exact ⟨Nat.prime_two, Nat.prime_three, by decide, by decide,
    G, N₁, N₂, hN₁, hN₂, hN₁t, hN₂nt, hquot⟩

end Papers.arxiv_2311_11497
