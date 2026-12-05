module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "Some density results
   involving the average order of a finite group", arXiv:2303.04886,
   https://arxiv.org/abs/2303.04886, DOI: https://doi.org/10.1080/00927872.2023.2189962.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04886.Defs

import Papers.arxiv_2303_04886.AbelianDensity
import Papers.arxiv_2303_04886.PGroupRatio
import Mathlib.Tactic.Positivity

/-!
# Nilpotent Density and Main Theorems (`arXiv:2303.04886`)

Formalizes Claim 2.7, Theorem 1.2 (density of $O_{\mathcal{N}}$ in $[0, \infty)$), Corollary 1.3
(density of $O_{\mathcal{C}}$ in $[0, \infty)$ for every class $\mathcal{C} \supseteq \mathcal{N}$,
in particular $O_{\mathcal{F}}$), and the Question 2.8 implication
($\overline{O_{\mathcal{P}}} = [0, \infty) \implies \overline{O_{\mathcal{N}}} = [0, \infty)$)
of Mihai-Silviu Lazorec, *Some density results involving the average order of a finite group*
(`arXiv:2303.04886`).

## Main declarations

* `Papers.arxiv_2303_04886.claim_2_7`, `Papers.arxiv_2303_04886.claim_2_7_Ico`: Claim 2.7,
  every $a \ge 0$ (in particular $a \in [0, 1)$) is an adherent point of $O_{\mathcal{N}}$.
* `Papers.arxiv_2303_04886.theorem_1_2`, `Papers.arxiv_2303_04886.theorem_1_2_dense`:
  Theorem 1.2, $O_{\mathcal{N}}$ is dense in $[0, \infty)$ ($\overline{O_{\mathcal{N}}} =
  [0, \infty)$).
* `Papers.arxiv_2303_04886.corollary_1_3`, `Papers.arxiv_2303_04886.corollary_1_3_dense`,
  `Papers.arxiv_2303_04886.corollary_1_3_all_finite`,
  `Papers.arxiv_2303_04886.corollary_1_3_all_finite_dense`: Corollary 1.3, for every class
  $\mathcal{C}$ of finite groups containing $\mathcal{N}$, $O_{\mathcal{C}}$ is dense in
  $[0, \infty)$, and in particular $O_{\mathcal{F}}$ is dense in $[0, \infty)$.
* `Papers.arxiv_2303_04886.question_2_8_implies_theorem_1_2`,
  `Papers.arxiv_2303_04886.question_2_8_dense_implies_theorem_1_2`: remark following
  Question 2.8 showing that density of $O_{\mathcal{P}}$ in $[0, \infty)$ would imply
  Theorem 1.2.

## Source correspondence

* Section 1 (`main.tex:83-87`): `theorem_1_2`, `theorem_1_2_dense`,
  `corollary_1_3`, `corollary_1_3_dense`, `corollary_1_3_all_finite`,
  `corollary_1_3_all_finite_dense`.
* Section 2 (`main.tex:183-211`): `claim_2_7`,
  `question_2_8_implies_theorem_1_2`, `question_2_8_dense_implies_theorem_1_2`.

## Formalization Notes

None (Claim 2.7 uses the repaired $m = 2$ case of Claim 2.6 together with the explicit
$N_p \rtimes C_p$ $p$-group family).
-/

public section

namespace Papers.arxiv_2303_04886

open Filter Topology
open scoped Finset

universe u

/-! ### Claim 2.7: Adherence of `[0, 1)` to `O_N` -/

section Claim27

private def elemAbelianSubgroup (I : Finset ℕ) : Subgroup (ElemAbelianPrimePow 2 I) where
  carrier := { f | ∀ n : I, f n 1 = 1 }
  mul_mem' ha hb n := by rw [Pi.mul_apply, Pi.mul_apply, ha n, hb n, mul_one]
  one_mem' _ := rfl
  inv_mem' ha n := by rw [Pi.inv_apply, Pi.inv_apply, ha n, inv_one]

private noncomputable def elemAbelianSubgroupEquiv (I : Finset ℕ) :
    ElemAbelianPrimePow 1 I ≃* elemAbelianSubgroup I where
  toFun g :=
    ⟨fun n k ↦ if hk : (k : ℕ) < 1 then g n ⟨k, hk⟩ else 1, fun n ↦ by
      have h1 : ¬ ((1 : Fin 2) : ℕ) < 1 := by decide
      exact dite_eq_right h1⟩
  invFun f n k := f.1 n ⟨k.1, by omega⟩
  left_inv g := by
    ext n k
    dsimp only
    have hk : (k : ℕ) < 1 := k.isLt
    rw [dite_eq_left hk]
  right_inv f := by
    ext n k
    dsimp only
    rcases Nat.lt_trichotomy (k : ℕ) 1 with hk | hk | hk
    · rw [dite_eq_left hk]
    · have hk_eq : k = (1 : Fin 2) := Fin.ext hk
      rw [dite_eq_right (by omega : ¬ (k : ℕ) < 1), hk_eq, f.2 n]
    · exact absurd k.isLt (by omega)
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    funext n k
    change (if hk : (k : ℕ) < 1 then (g₁ * g₂) n ⟨k, hk⟩ else 1) =
      (if hk : (k : ℕ) < 1 then g₁ n ⟨k, hk⟩ else 1) *
        (if hk : (k : ℕ) < 1 then g₂ n ⟨k, hk⟩ else 1)
    by_cases hk : (k : ℕ) < 1
    · rw [dite_eq_left hk, dite_eq_left hk, dite_eq_left hk]; rfl
    · rw [dite_eq_right hk, dite_eq_right hk, dite_eq_right hk, mul_one]

private lemma claim_2_7_zero :
    (0 : ℝ) ∈ closure (avgOrderRatioSet.{u} FiniteNilpotentClass) := by
  refine mem_closure_of_tendsto tendsto_semidirectPGroup_ratio_zero ?_
  exact Eventually.of_forall fun n ↦ semidirectPGroup_ratio_mem_nilpotent.{u} (nthPrime_prime n)

private lemma claim_2_7_pos {a : ℝ} (ha0 : 0 < a) :
    a ∈ closure (avgOrderRatioSet.{u} FiniteNilpotentClass) := by
  let g : ℕ → ℝ := fun n ↦
    (Monoid.averageOrder (SemidirectPGroup (nthPrime n)) : ℝ) /
      (Monoid.averageOrder (NormalAbelianPGroup (nthPrime n)) : ℝ)
  have hev : ∀ᶠ n in atTop, g n < a :=
    tendsto_semidirectPGroup_ratio_zero.eventually (gt_mem_nhds ha0)
  obtain ⟨N₀, hN₀⟩ := hev.exists_forall_of_atTop
  let N : ℕ := max N₀ 4
  have hN_ge4 : 4 ≤ N := le_max_right N₀ 4
  have hN_ge1 : 1 ≤ N := le_trans (by omega) hN_ge4
  have hgN_lt : g N < a := hN₀ N (le_max_left N₀ 4)
  let pN : ℕ := nthPrime N
  have hpN : pN.Prime := nthPrime_prime N
  have : NeZero pN := ⟨hpN.ne_zero⟩
  have : NeZero (pN ^ 3) := ⟨pow_ne_zero 3 hpN.ne_zero⟩
  have : Fact pN.Prime := ⟨hpN⟩
  have : Finite (NormalAbelianPGroup pN) :=
    Finite.of_equiv _ (zeroSumCubeEquivFin pN hpN).toEquiv.symm
  have : Finite (SemidirectPGroup pN) :=
    Finite.of_equiv (NormalAbelianPGroup pN × Multiplicative (ZMod pN))
      { toFun := fun q ↦ SemidirectProduct.mk q.1 q.2
        invFun := fun x ↦ (x.left, x.right)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have : Group.IsNilpotent (SemidirectPGroup pN) :=
    (isPGroup_semidirectPGroup hpN).isNilpotent
  have hoGN_pos : (0 : ℝ) < (Monoid.averageOrder (SemidirectPGroup pN) : ℝ) :=
    Rat.cast_pos.mpr (Monoid.averageOrder_pos (SemidirectPGroup pN))
  have hoNN_pos : (0 : ℝ) < (Monoid.averageOrder (NormalAbelianPGroup pN) : ℝ) :=
    Rat.cast_pos.mpr (Monoid.averageOrder_pos (NormalAbelianPGroup pN))
  have hgN_pos : 0 < g N := div_pos hoGN_pos hoNN_pos
  have ha_ge : 1 ≤ a / g N := (one_le_div hgN_pos).mpr hgN_lt.le
  obtain ⟨Iseq, hIseq, hlim⟩ :=
    exists_seq_elemAbelianRatio_two_tendsto ({N} : Finset ℕ) ha_ge
  let H_N : Subgroup (SemidirectPGroup pN) :=
    (SemidirectProduct.inl (φ := shiftMulAut pN)).range
  let e_N : NormalAbelianPGroup pN ≃* H_N :=
    MonoidHom.ofInjective (SemidirectProduct.inl_injective (φ := shiftMulAut pN))
  have havg_HN : Monoid.averageOrder (NormalAbelianPGroup pN) = Monoid.averageOrder H_N :=
    Monoid.averageOrder_congr e_N
  have h_mem : ∀ k : ℕ,
      g N * elemAbelianPrimeProdRatio 2 (Iseq k) ∈ avgOrderRatioSet.{u} FiniteNilpotentClass := by
    intro k
    have hnz : ∀ n : ℕ, NeZero (nthPrime n) := fun n ↦ ⟨(nthPrime_prime n).ne_zero⟩
    have : Finite (ElemAbelianPrimePow 2 (Iseq k)) := by
      have : ∀ i : Iseq k, Finite (Fin 2 → Multiplicative (ZMod (nthPrime i.1))) := fun i ↦ by
        have := hnz i.1
        infer_instance
      infer_instance
    have : Finite (ElemAbelianPrimePow 1 (Iseq k)) := by
      have : ∀ i : Iseq k, Finite (Fin 1 → Multiplicative (ZMod (nthPrime i.1))) := fun i ↦ by
        have := hnz i.1
        infer_instance
      infer_instance
    let Htilde : Subgroup (ElemAbelianPrimePow 2 (Iseq k)) := elemAbelianSubgroup (Iseq k)
    have hcard_G : Nat.card (ElemAbelianPrimePow 2 (Iseq k)) = ∏ n ∈ Iseq k, (nthPrime n) ^ 2 := by
      change Nat.card ((i : Iseq k) → Fin 2 → Multiplicative (ZMod (nthPrime i.1))) = _
      rw [Nat.card_pi]
      have hcard_each : ∀ i : Iseq k,
          Nat.card (Fin 2 → Multiplicative (ZMod (nthPrime i.1))) = (nthPrime i.1) ^ 2 :=
        fun i ↦ by
          have := hnz i.1
          rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Multiplicative (ZMod (nthPrime i.1))),
            Fintype.card_multiplicative, ZMod.card (nthPrime i.1),
            Nat.card_eq_fintype_card, Fintype.card_fin]
      simp_rw [hcard_each]
      exact Finset.prod_coe_sort (Iseq k) fun n ↦ (nthPrime n) ^ 2
    have hcop_G :
        (Nat.card (SemidirectPGroup pN)).Coprime (Nat.card (ElemAbelianPrimePow 2 (Iseq k))) := by
      rw [natCard_semidirectPGroup hpN, hcard_G]
      refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun n hn ↦ ?_)
      obtain ⟨hn1, hn_ne⟩ := hIseq k n hn
      have hn_ne' : n ≠ N := fun h ↦ hn_ne (Finset.mem_singleton.mpr h)
      have hp_ne : pN ≠ nthPrime n := fun heq ↦
        hn_ne' (nthPrime_inj hN_ge1 hn1 heq).symm
      exact ((Nat.coprime_primes hpN (nthPrime_prime n)).mpr hp_ne).pow_right 2
    have hcop_H : (Nat.card H_N).Coprime (Nat.card Htilde) :=
      (hcop_G.coprime_dvd_left (Subgroup.card_subgroup_dvd_card H_N)).coprime_dvd_right
        (Subgroup.card_subgroup_dvd_card Htilde)
    have havg_num :
        Monoid.averageOrder (SemidirectPGroup pN × ElemAbelianPrimePow 2 (Iseq k)) =
          Monoid.averageOrder (SemidirectPGroup pN) *
            Monoid.averageOrder (ElemAbelianPrimePow 2 (Iseq k)) :=
      lemma_2_3_i hcop_G
    have havg_Htilde :
        Monoid.averageOrder (ElemAbelianPrimePow 1 (Iseq k)) = Monoid.averageOrder Htilde :=
      Monoid.averageOrder_congr (elemAbelianSubgroupEquiv (Iseq k))
    have havg_den :
        Monoid.averageOrder (H_N.prod Htilde) =
          Monoid.averageOrder (NormalAbelianPGroup pN) *
            Monoid.averageOrder (ElemAbelianPrimePow (2 - 1) (Iseq k)) := by
      rw [Monoid.averageOrder_congr (Subgroup.prodEquiv H_N Htilde),
        lemma_2_3_i hcop_H, havg_HN, ← havg_Htilde]
    have hratio_eq :
        g N * elemAbelianPrimeProdRatio 2 (Iseq k) =
          (Monoid.averageOrder (SemidirectPGroup pN × ElemAbelianPrimePow 2 (Iseq k)) : ℝ) /
            (Monoid.averageOrder (H_N.prod Htilde) : ℝ) := by
      rw [havg_num, havg_den, elemAbelianPrimeProdRatio_def]
      push_cast
      dsimp only [g, pN]
      ring
    rw [hratio_eq]
    exact mem_avgOrderRatioSet_nilpotent_of_type.{u} (H_N.prod Htilde)
  have h_tendsto :
      Tendsto (fun k ↦ g N * elemAbelianPrimeProdRatio 2 (Iseq k)) atTop (𝓝 a) := by
    have h := (tendsto_const_nhds (x := g N)).mul hlim
    rwa [mul_div_cancel₀ a hgN_pos.ne'] at h
  exact mem_closure_of_tendsto h_tendsto (Eventually.of_forall h_mem)

/-- Claim 2.7 (`main.tex:183`): every $a \ge 0$ (and in particular every $a \in [0, 1)$) is an
adherent point of $O_{\mathcal{N}}$. -/
theorem claim_2_7 {a : ℝ} (ha0 : 0 ≤ a) :
    a ∈ closure (avgOrderRatioSet.{u} FiniteNilpotentClass) := by
  rcases eq_or_lt_of_le ha0 with rfl | hpos
  · exact claim_2_7_zero.{u}
  · exact claim_2_7_pos.{u} hpos

/-- Subset formulation of Claim 2.7 (`main.tex:183`):
$[0, 1) \subseteq \overline{O_{\mathcal{N}}}$. -/
theorem claim_2_7_Ico :
    Set.Ico (0 : ℝ) 1 ⊆ closure (avgOrderRatioSet.{u} FiniteNilpotentClass) :=
  fun _ ha ↦ claim_2_7 ha.1

end Claim27

/-! ### Theorem 1.2, Corollary 1.3, and Question 2.8 -/

section MainTheorems

/-- Theorem 1.2 (`main.tex:83`): the closure of $O_{\mathcal{N}}$ in $\mathbb{R}$ is
$[0, \infty)$. -/
theorem theorem_1_2 :
    closure (avgOrderRatioSet.{u} FiniteNilpotentClass) = Set.Ici (0 : ℝ) := by
  refine Set.Subset.antisymm (closure_avgOrderRatioSet_subset_Ici FiniteNilpotentClass) ?_
  intro a ha
  rcases lt_or_ge a 1 with ha1 | ha1
  · exact claim_2_7_Ico ⟨ha, ha1⟩
  · have hsub : elemAbelianRatioSet 2 ∅ ⊆ avgOrderRatioSet.{u} FiniteNilpotentClass :=
      (elemAbelianRatioSet_subset_avgOrderRatioSet.{u} (by omega) ∅).trans
        (avgOrderRatioSet_mono (fun _ _ _ ↦ finiteNilpotent_of_finiteAbelian))
    exact closure_mono hsub (claim_2_5_two.symm ▸ ha1)

/-- Subspace density formulation of Theorem 1.2: $O_{\mathcal{N}}$ is dense in $[0, \infty)$. -/
theorem theorem_1_2_dense :
    Dense ((↑) ⁻¹' avgOrderRatioSet.{u} FiniteNilpotentClass : Set (Set.Ici (0 : ℝ))) :=
  (closure_eq_iff_dense_subtype (avgOrderRatioSet_subset_Ici FiniteNilpotentClass)
    isClosed_Ici).mp theorem_1_2

/-- Corollary 1.3 (`main.tex:87`): for any class $\mathcal{C}$ of finite groups containing
$\mathcal{N}$, the closure of $O_{\mathcal{C}}$ in $\mathbb{R}$ is $[0, \infty)$. -/
theorem corollary_1_3 {C : FiniteGroupPred.{u}}
    (hsub : ∀ (G : Type u) [Group G] [Finite G], FiniteNilpotentClass G → C G) :
    closure (avgOrderRatioSet.{u} C) = Set.Ici (0 : ℝ) :=
  Set.Subset.antisymm (closure_avgOrderRatioSet_subset_Ici C)
    (theorem_1_2.{u} ▸ closure_mono (avgOrderRatioSet_mono hsub))

/-- Subspace density formulation of Corollary 1.3: for $\mathcal{N} \subseteq \mathcal{C}$,
$O_{\mathcal{C}}$ is dense in $[0, \infty)$. -/
theorem corollary_1_3_dense {C : FiniteGroupPred.{u}}
    (hsub : ∀ (G : Type u) [Group G] [Finite G], FiniteNilpotentClass G → C G) :
    Dense ((↑) ⁻¹' avgOrderRatioSet.{u} C : Set (Set.Ici (0 : ℝ))) :=
  (closure_eq_iff_dense_subtype (avgOrderRatioSet_subset_Ici C) isClosed_Ici).mp
    (corollary_1_3 hsub)

/-- Special case of Corollary 1.3 (`main.tex:87`): the closure of $O_{\mathcal{F}}$ in
$\mathbb{R}$ is $[0, \infty)$. -/
theorem corollary_1_3_all_finite :
    closure (avgOrderRatioSet.{u} FiniteGroupClass) = Set.Ici (0 : ℝ) :=
  corollary_1_3 (fun _ _ _ _ ↦ trivial)

/-- Subspace density special case of Corollary 1.3: $O_{\mathcal{F}}$ is dense in
$[0, \infty)$. -/
theorem corollary_1_3_all_finite_dense :
    Dense ((↑) ⁻¹' avgOrderRatioSet.{u} FiniteGroupClass : Set (Set.Ici (0 : ℝ))) :=
  corollary_1_3_dense (fun _ _ _ _ ↦ trivial)

/-- Remark preceding Question 2.8 (`main.tex:209-211`): an affirmative answer to Question 2.8
($\overline{O_{\mathcal{P}}} = [0, \infty)$) implies Theorem 1.2 because
$\mathcal{P} \subseteq \mathcal{N}$. -/
theorem question_2_8_implies_theorem_1_2
    (hP : closure (avgOrderRatioSet.{u} FinitePGroupClass) = Set.Ici (0 : ℝ)) :
    closure (avgOrderRatioSet.{u} FiniteNilpotentClass) = Set.Ici (0 : ℝ) := by
  refine Set.Subset.antisymm (closure_avgOrderRatioSet_subset_Ici FiniteNilpotentClass) ?_
  have hsub : avgOrderRatioSet.{u} FinitePGroupClass ⊆ avgOrderRatioSet.{u} FiniteNilpotentClass :=
    avgOrderRatioSet_mono (fun _ _ _ ↦ finiteNilpotent_of_finitePGroup)
  exact hP ▸ closure_mono hsub

/-- Subspace density formulation of the Question 2.8 implication. -/
theorem question_2_8_dense_implies_theorem_1_2
    (hP : Dense ((↑) ⁻¹' avgOrderRatioSet.{u} FinitePGroupClass : Set (Set.Ici (0 : ℝ)))) :
    Dense ((↑) ⁻¹' avgOrderRatioSet.{u} FiniteNilpotentClass : Set (Set.Ici (0 : ℝ))) :=
  (closure_eq_iff_dense_subtype (avgOrderRatioSet_subset_Ici FiniteNilpotentClass)
    isClosed_Ici).mp
      (question_2_8_implies_theorem_1_2
        ((closure_eq_iff_dense_subtype (avgOrderRatioSet_subset_Ici FinitePGroupClass)
          isClosed_Ici).mpr hP))

end MainTheorems

end Papers.arxiv_2303_04886
