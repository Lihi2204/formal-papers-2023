module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nijara Konch, A. Bharali, S. Pirzada, "On
   the eigenvalues and energy of the $A_\alpha$-matrix of graphs", arXiv:2304.00554,
   https://arxiv.org/abs/2304.00554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00554.Counterexamples
public import Papers.arxiv_2304_00554.EnergyLowerBounds
public import Papers.arxiv_2304_00554.ZeroDevEnergyBounds
public import Papers.arxiv_2304_00554.EnergyUpperBounds

import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 4 Energy Counterexamples (`arXiv:2304.00554`)

Formalizes genuine simple-graph counterexamples for all Section 4 energy-bound discrepancies in the
compiled source of Konch–Bharali–Pirzada (`arXiv:2304.00554`), using standard Lean axioms only:

* Section 4 lower-bound counterexamples:
  - `counterexample_thm_2_1_strictness`: $K_2$ ($\alpha \in [0, 1)$) and $P_3$ ($\alpha = 0$)
    attaining equality in `\label{theorem2.1}`.
  - `counterexample_thm_3_disconnected_two_c3`: $2C_3$ ($\alpha = 0$) and $K_2 \sqcup K_1$
    ($\alpha = 1/2$) attaining Oboudi–AM-GM equality with only two distinct eigenvalues.
  - `counterexample_thm_3_connected_p4`: $P_4$ ($\alpha = 0$) satisfying condition `(ii)` while
    strictly failing equality.
  - `counterexample_cor_thm_4_missing_alpha_sq`: $K_{1,12}$ ($\alpha = 0$) refuting the missing
    $\alpha^2$ factor in the non-regular corollary of `\label{theorem4}`.
  - `counterexample_cor_thm_4_nonregular_bound`: $K_{12} + v_0(5)$ ($\alpha = 13/14$) refuting
    even the $\alpha^2$-repaired bound with $\Delta - \bar{p}$ denominator via block-equitable
    cubic IVT.
* Section 4 upper-bound counterexamples:
  - `counterexample_thm_5_empty`: $K_1$ attaining equality in `\label{theorem5}` and its corollary.
  - `counterexample_cor_thm_5_regular_two_k2`: $2K_2$ attaining equality in the regular corollary
    of `\label{theorem5}`.
-/

public section

open scoped Matrix Polynomial Finset
open SimpleGraph

namespace Papers.arxiv_2304_00554

/-! ### 1. Clique-Pendant Graph and Equitable Block Helpers -/

section GraphAndHelpers

/-- The `13`-vertex graph `K_{12} + v_0(5)`: vertices `0..11` form a `12`-clique `K_{12}`, and
vertex `12` is adjacent precisely to `{0, 1, 2, 3, 4}`. -/
def cliquePendantGraph : SimpleGraph (Fin 13) where
  Adj u v :=
    u ≠ v ∧ ((u.1 < 12 ∧ v.1 < 12) ∨ (u.1 = 12 ∧ v.1 < 5) ∨ (v.1 = 12 ∧ u.1 < 5))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, h | h | h⟩
    · exact ⟨hne.symm, Or.inl ⟨h.2, h.1⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨h.1, h.2⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨h.1, h.2⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `cliquePendantGraph`. -/
theorem cliquePendantGraph_adj (u v : Fin 13) :
    cliquePendantGraph.Adj u v ↔
      u ≠ v ∧ ((u.1 < 12 ∧ v.1 < 12) ∨ (u.1 = 12 ∧ v.1 < 5) ∨ (v.1 = 12 ∧ u.1 < 5)) :=
  Iff.rfl

/-- Definitional expansion of `cliquePendantGraph`. -/
theorem cliquePendantGraph_def :
    cliquePendantGraph =
      { Adj := fun u v : Fin 13 ↦
          u ≠ v ∧ ((u.1 < 12 ∧ v.1 < 12) ∨ (u.1 = 12 ∧ v.1 < 5) ∨ (v.1 = 12 ∧ u.1 < 5))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  ext u v
  exact cliquePendantGraph_adj u v

/-- Decidable adjacency on `cliquePendantGraph`. -/
instance instDecidableRelCliquePendantGraphAdj : DecidableRel cliquePendantGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (cliquePendantGraph_adj u v)

private lemma isRegularOfDegree_conv {V : Type*} {G : SimpleGraph V}
    {lf₁ lf₂ : G.LocallyFinite} {d : ℕ}
    (h : @SimpleGraph.IsRegularOfDegree V G lf₁ d) :
    @SimpleGraph.IsRegularOfDegree V G lf₂ d := fun v ↦ by
  convert h v

private lemma isRegular_conv {V : Type*} {G : SimpleGraph V}
    {lf₁ lf₂ : G.LocallyFinite}
    (h : @SimpleGraph.IsRegular V G lf₁) :
    @SimpleGraph.IsRegular V G lf₂ :=
  let ⟨d, hd⟩ := h
  ⟨d, isRegularOfDegree_conv hd⟩

private lemma not_isRegular_conv {V : Type*} {G : SimpleGraph V}
    {lf₁ lf₂ : G.LocallyFinite}
    (h : ¬ @SimpleGraph.IsRegular V G lf₁) :
    ¬ @SimpleGraph.IsRegular V G lf₂ := fun hr ↦
  h (isRegular_conv hr)

private lemma convexAdjSpectrum_starGraph_zero {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (r : V) :
    (starGraph r).convexAdjSpectrum 0 =
      {Real.sqrt ((Fintype.card V : ℝ) - 1), -Real.sqrt ((Fintype.card V : ℝ) - 1)} +
        Multiset.replicate (Fintype.card V - 2) (0 : ℝ) := by
  rw [← (IsBipartite.starGraph r).convexLapSpectrum_eq_convexAdjSpectrum 0,
    convexLapSpectrum_starGraph hV r 0]
  have hsq : Real.sqrt ((0 : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ 2 +
      4 * ((Fintype.card V : ℝ) - 1) * (1 - 2 * 0)) =
      2 * Real.sqrt ((Fintype.card V : ℝ) - 1) := by
    rw [show (0 : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ 2 +
          4 * ((Fintype.card V : ℝ) - 1) * (1 - 2 * 0) =
          2 ^ 2 * ((Fintype.card V : ℝ) - 1) by ring,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
  rw [hsq, zero_mul, zero_add, zero_sub]
  simp only [Multiset.insert_eq_cons, Multiset.singleton_add, Multiset.cons_add]
  congr 1; · ring
  congr 1; · ring

private lemma charpoly_diag_add_blockEquitableMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) (d c : ι → ℝ) (b : Matrix ι ι ℝ) :
    (Matrix.diagonal (fun u : Σ i : ι, Fin (p i) ↦ d u.1) +
        Matrix.blockEquitableMatrix p c b).charpoly =
      (Matrix.diagonal d + Matrix.blockEquitableQuotient p c b).charpoly *
        ∏ i : ι, (Polynomial.X - Polynomial.C (d i - c i)) ^ (p i - 1) := by
  let M : Matrix (Σ i : ι, Fin (p i)) (Σ i : ι, Fin (p i)) ℝ :=
    Matrix.diagonal (fun u ↦ d u.1) + Matrix.blockEquitableMatrix p c b
  let Q : Matrix ι ι ℝ := Matrix.diagonal d + Matrix.blockEquitableQuotient p c b
  have hConstAct : ∀ {x : (Σ i : ι, Fin (p i)) → ℝ}, x ∈ Matrix.blockConstSubspace p →
      ∀ (i : ι) (a : Fin (p i)),
      (M *ᵥ x) ⟨i, a⟩ = (Q *ᵥ fun j ↦ x ⟨j, ⟨0, hp j⟩⟩) i := by
    intro x hx i a
    rw [show M = Matrix.diagonal (fun u ↦ d u.1) + Matrix.blockEquitableMatrix p c b from rfl,
      Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
      Matrix.mulVec_blockEquitableMatrix_of_mem_blockConstSubspace p hp c b hx,
      show Q = Matrix.diagonal d + Matrix.blockEquitableQuotient p c b from rfl,
      Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, hx i a ⟨0, hp i⟩]
  have hZeroAct : ∀ {x : (Σ i : ι, Fin (p i)) → ℝ}, x ∈ Matrix.blockZeroSumSubspace p →
      ∀ (i : ι) (a : Fin (p i)),
      (M *ᵥ x) ⟨i, a⟩ = (d i - c i) * x ⟨i, a⟩ := by
    intro x hx i a
    rw [show M = Matrix.diagonal (fun u ↦ d u.1) + Matrix.blockEquitableMatrix p c b from rfl,
      Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
      Matrix.mulVec_blockEquitableMatrix_of_mem_blockZeroSumSubspace p c b hx]
    ring
  have hConstInv : ∀ x ∈ Matrix.blockConstSubspace p,
      M.mulVecLin x ∈ Matrix.blockConstSubspace p := by
    intro x hx i a a'
    simp only [Matrix.mulVecLin_apply, hConstAct hx]
  have hZeroInv : ∀ x ∈ Matrix.blockZeroSumSubspace p,
      M.mulVecLin x ∈ Matrix.blockZeroSumSubspace p := by
    intro x hx i
    have hcongr : ∑ a : Fin (p i), (M *ᵥ x) ⟨i, a⟩ = ∑ a : Fin (p i), (d i - c i) * x ⟨i, a⟩ :=
      Finset.sum_congr rfl fun a _ ↦ hZeroAct hx i a
    simp only [Matrix.mulVecLin_apply, hcongr, ← Finset.mul_sum, hx i, mul_zero]
  have hfactor :
      M.charpoly =
        (M.mulVecLin.restrict hConstInv).charpoly * (M.mulVecLin.restrict hZeroInv).charpoly := by
    rw [← Matrix.charpoly_mulVecLin M]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin
      (Matrix.isCompl_blockConstSubspace_blockZeroSumSubspace p hp) hConstInv hZeroInv
  have hConstCharpoly : (M.mulVecLin.restrict hConstInv).charpoly = Q.charpoly := by
    have hconj :
        (Matrix.blockConstEquiv p hp).conj Q.mulVecLin = M.mulVecLin.restrict hConstInv := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext ⟨i, a⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Matrix.blockConstEquiv_apply, Matrix.mulVecLin_apply, LinearMap.restrict_apply]
      exact (hConstAct x.2 i a).symm
    rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin]
  let D : Matrix (Σ i : ι, Fin (p i - 1)) (Σ i : ι, Fin (p i - 1)) ℝ :=
    Matrix.diagonal fun u ↦ d u.1 - c u.1
  have hZeroCharpoly :
      (M.mulVecLin.restrict hZeroInv).charpoly =
        ∏ i : ι, (Polynomial.X - Polynomial.C (d i - c i)) ^ (p i - 1) := by
    have hconj :
        (Matrix.blockZeroSumEquiv p hp).conj D.mulVecLin = M.mulVecLin.restrict hZeroInv := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext ⟨i, a⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.restrict_apply, Matrix.mulVecLin_apply]
      rw [hZeroAct x.2 i a]
      by_cases ha : a.1 = 0
      · have ha0 : a = ⟨0, hp i⟩ := Fin.ext ha
        rw [ha0, Matrix.blockZeroSumEquiv_apply_zero]
        have hsum := x.2 i
        have heq : p i - 1 + 1 = p i := Nat.sub_add_cancel (hp i)
        have hsplit : ∑ a' : Fin (p i), (x : (Σ j : ι, Fin (p j)) → ℝ) ⟨i, a'⟩ =
            (x : (Σ j : ι, Fin (p j)) → ℝ) ⟨i, ⟨0, hp i⟩⟩ +
              ∑ k : Fin (p i - 1), (x : (Σ j : ι, Fin (p j)) → ℝ)
                ⟨i, ⟨k.1 + 1, by have := k.2; omega⟩⟩ := by
          rw [← (finCongr heq).sum_comp, Fin.sum_univ_succ]
          congr 1
        rw [hsplit] at hsum
        have hdiag :
            ∑ k : Fin (p i - 1), (D *ᵥ (Matrix.blockZeroSumEquiv p hp).symm x) ⟨i, k⟩ =
              (d i - c i) * ∑ k : Fin (p i - 1),
                (x : (Σ j : ι, Fin (p j)) → ℝ)
                  ⟨i, ⟨k.1 + 1, by have := k.2; omega⟩⟩ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [D, Matrix.mulVec_diagonal]
        have hneg : -(∑ k : Fin (p i - 1),
            (x : (Σ j : ι, Fin (p j)) → ℝ)
              ⟨i, ⟨k.1 + 1, by have := k.2; omega⟩⟩) =
            (x : (Σ j : ι, Fin (p j)) → ℝ) ⟨i, ⟨0, hp i⟩⟩ := by linarith
        rw [hdiag, ← mul_neg, hneg]
      · rw [Matrix.blockZeroSumEquiv_apply_of_ne_zero p hp _ i ha]
        simp only [D, Matrix.mulVec_diagonal, Matrix.blockZeroSumEquiv_symm_apply]
        have ha1 : (⟨a.1 - 1 + 1, by have := a.2; omega⟩ : Fin (p i)) = a :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero ha))
        rw [ha1]
    rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin,
      Matrix.charpoly_diagonal, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hfactor, hConstCharpoly, hZeroCharpoly]

end GraphAndHelpers

/-! ### 2. Section 4 Lower-Bound Counterexamples -/

section Section4LowerBounds

/-- Disproof of strictness in $E(A_\alpha(G)) \ge \sqrt{2y}$ for connected graphs:
`(⊤ : SimpleGraph (Fin 2))` attains equality $E(A_\alpha(K_2)) = \sqrt{2y}$ for every
$\alpha \in [0, 1)$, and the non-complete connected graph `pathGraph 3` attains equality at
$\alpha = 0$ ($2\sqrt{2} = \sqrt{8}$). -/
theorem counterexample_thm_2_1_strictness :
    ((⊤ : SimpleGraph (Fin 2)).Connected ∧ 2 ≤ Fintype.card (Fin 2) ∧
        1 ≤ #(⊤ : SimpleGraph (Fin 2)).edgeFinset ∧
        ∀ α ∈ Set.Ico (0 : ℝ) 1,
          convexAdjEnergy (⊤ : SimpleGraph (Fin 2)) α =
            Real.sqrt (2 * convexAdjEnergyVar (⊤ : SimpleGraph (Fin 2)) α)) ∧
      ((pathGraph 3).Connected ∧ 2 ≤ Fintype.card (Fin 3) ∧
        1 ≤ #(pathGraph 3).edgeFinset ∧
        convexAdjEnergy (pathGraph 3) 0 =
          Real.sqrt (2 * convexAdjEnergyVar (pathGraph 3) 0) ∧
        convexAdjEnergy (pathGraph 3) 0 = 2 * Real.sqrt 2) := by
  have hk2_conn : (⊤ : SimpleGraph (Fin 2)).Connected := connected_top
  have hk2_m : 1 ≤ #(⊤ : SimpleGraph (Fin 2)).edgeFinset := by decide
  have hk2_eq : ∀ α ∈ Set.Ico (0 : ℝ) 1,
      convexAdjEnergy (⊤ : SimpleGraph (Fin 2)) α =
        Real.sqrt (2 * convexAdjEnergyVar (⊤ : SimpleGraph (Fin 2)) α) := by
    intro α ⟨_, hα1⟩
    refine (thm_2_1_convexAdjEnergy_eq_sqrt_two_var_iff (⊤ : SimpleGraph (Fin 2)) α).mpr ?_
    right
    refine ⟨le_rfl, 1 - α, sub_pos.mpr hα1, ?_⟩
    rw [lemma_1_convexAdjSpectrum_top α,
      isRegularOfDegree_convexAdjMean_eq (IsRegularOfDegree.top (V := Fin 2)) α]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.sub_self, Multiset.replicate_zero, add_zero]
    rw [show (2 : ℝ) - 1 = α * (2 - 1 : ℕ) + (1 - α) by push_cast; ring,
      show α * 2 - 1 = α * (2 - 1 : ℕ) - (1 - α) by push_cast; ring,
      Multiset.insert_eq_cons, Multiset.singleton_add]
    rfl
  let hp3_iso : pathGraph 3 ≃g starGraph (1 : Fin 3) :=
    { toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := fun {u v} ↦ by
        fin_cases u <;> fin_cases v <;> simp [pathGraph_adj, starGraph_adj] }
  have hp3_spec : (pathGraph 3).convexAdjSpectrum 0 =
      {Real.sqrt 2, -Real.sqrt 2} + Multiset.replicate 1 (0 : ℝ) := by
    rw [convexAdjSpectrum_def, hp3_iso.convexAdjCharpoly_eq 0, ← convexAdjSpectrum_def,
      convexAdjSpectrum_starGraph_zero (by decide) (1 : Fin 3), Fintype.card_fin]
    norm_num
  have hp3_mean : convexAdjMean (pathGraph 3) 0 = 0 := by
    rw [convexAdjMean_def]; ring
  have hp3_eq : convexAdjEnergy (pathGraph 3) 0 =
      Real.sqrt (2 * convexAdjEnergyVar (pathGraph 3) 0) := by
    refine (thm_2_1_convexAdjEnergy_eq_sqrt_two_var_iff (pathGraph 3) 0).mpr ?_
    right
    refine ⟨by decide, Real.sqrt 2, Real.sqrt_pos.mpr (by norm_num), ?_⟩
    rw [hp3_spec, hp3_mean, Fintype.card_fin]
    simp [zero_add, zero_sub]
  have hp3_val : convexAdjEnergy (pathGraph 3) 0 = 2 * Real.sqrt 2 := by
    rw [convexAdjEnergy_eq_sum_spec, hp3_spec, hp3_mean]
    simp [Multiset.insert_eq_cons, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    ring
  have hp3_m : 1 ≤ #(pathGraph 3).edgeFinset := by decide
  exact ⟨⟨hk2_conn, le_rfl, hk2_m, hk2_eq⟩,
    ⟨connected_pathGraph_add_one 2, by decide, hp3_m, hp3_eq, hp3_val⟩⟩

/-- Disproof of the four-case Oboudi–AM-GM equality characterization for disconnected graphs:
both `cycleGraph 3 ⊕g cycleGraph 3` at `α = 0` and
`(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 1))` at `α = 1 / 2` attain equality in the
Oboudi–AM-GM energy lower bound while having only two distinct eigenvalues. -/
theorem counterexample_thm_3_disconnected_two_c3 :
    let G₁ := cycleGraph 3 ⊕g cycleGraph 3
    let G₂ := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 1))
    let s0₁ := sortedConvexAdjAbsDev G₁ 0 ⟨0, by decide⟩
    let slast₁ := sortedConvexAdjAbsDev G₁ 0 ⟨Fintype.card (Fin 3 ⊕ Fin 3) - 1, by decide⟩
    let s0₂ := sortedConvexAdjAbsDev G₂ (1 / 2) ⟨0, by decide⟩
    let slast₂ := sortedConvexAdjAbsDev G₂ (1 / 2) ⟨Fintype.card (Fin 2 ⊕ Fin 1) - 1, by decide⟩
    (2 ≤ Fintype.card (Fin 3 ⊕ Fin 3) ∧ 1 ≤ #G₁.edgeFinset ∧
        convexAdjEnergy G₁ 0 =
          2 * Real.sqrt (convexAdjEnergyVar G₁ 0 * (Fintype.card (Fin 3 ⊕ Fin 3) : ℝ)) *
            (Real.sqrt (s0₁ * slast₁) / (s0₁ + slast₁)) ∧
        convexAdjEnergy G₁ 0 = 8 ∧
        ¬ G₁.IsRegularOfDegree 1 ∧
        Fintype.card (Fin 3 ⊕ Fin 3) ≠
          2 * #G₁.edgeFinset / Fintype.card (Fin 3 ⊕ Fin 3) + 1 ∧
        (G₁.convexAdjSpectrum 0).toFinset = {2, -1} ∧
        (1 : ℝ) ∉ G₁.convexAdjSpectrum 0 ∧ (-2 : ℝ) ∉ G₁.convexAdjSpectrum 0) ∧
      (2 ≤ Fintype.card (Fin 2 ⊕ Fin 1) ∧ 1 ≤ #G₂.edgeFinset ∧
        convexAdjEnergy G₂ (1 / 2) =
          2 * Real.sqrt (convexAdjEnergyVar G₂ (1 / 2) * (Fintype.card (Fin 2 ⊕ Fin 1) : ℝ)) *
            (Real.sqrt (s0₂ * slast₂) / (s0₂ + slast₂)) ∧
        convexAdjEnergy G₂ (1 / 2) = 4 / 3 ∧
        ¬ G₂.IsRegular ∧
        (G₂.convexAdjSpectrum (1 / 2)).toFinset = {1, 0} ∧
        convexAdjMean G₂ (1 / 2) = 1 / 3 ∧
        (-1 / 3 : ℝ) ∉ G₂.convexAdjSpectrum (1 / 2)) := by
  intro G₁ G₂ s0₁ slast₁ s0₂ slast₂
  have hc3_deg : ∀ v : Fin 3, (cycleGraph 3).degree v = 2 := fun _ ↦ cycleGraph_degree_three_le
  have hc3_m : #(cycleGraph 3).edgeFinset = 3 := by
    have hsum := (cycleGraph 3).sum_degrees_eq_twice_card_edges
    simp_rw [hc3_deg] at hsum; norm_num at hsum; omega
  have hg1_m : #G₁.edgeFinset = 6 := by
    rw [card_edgeFinset_sum, hc3_m]
  have hg1_reg : G₁.IsRegularOfDegree 2 := fun x ↦ by
    rcases x with a | a <;> [rw [degree_sum_inl]; rw [degree_sum_inr]] <;> exact hc3_deg a
  have hg1_nreg1 : ¬ G₁.IsRegularOfDegree 1 := fun h ↦ by
    have := (h (Sum.inl 0)).symm.trans (hg1_reg (Sum.inl 0)); omega
  let hc3_iso : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := fun {u v} ↦ by rw [cycleGraph_three_eq_top]; rfl }
  have hc3_spec : (cycleGraph 3).convexAdjSpectrum 0 =
      {(2 : ℝ)} + Multiset.replicate 2 (-1 : ℝ) := by
    rw [convexAdjSpectrum_def, hc3_iso.convexAdjCharpoly_eq 0, ← convexAdjSpectrum_def,
      lemma_1_convexAdjSpectrum_top (V := Fin 3) 0]
    norm_num
  have hg1_spec : G₁.convexAdjSpectrum 0 =
      Multiset.replicate 2 (2 : ℝ) + Multiset.replicate 4 (-1 : ℝ) := by
    rw [convexAdjSpectrum_sum, hc3_spec, ← Multiset.replicate_one (2 : ℝ)]
    ext x
    simp only [Multiset.count_add, Multiset.count_replicate]
    split_ifs <;> omega
  have hg1_mean : convexAdjMean G₁ 0 = 0 := by rw [convexAdjMean_def]; ring
  have hg1_tofin : (G₁.convexAdjSpectrum 0).toFinset = {2, -1} := by
    ext x; simp [hg1_spec]
  have hg1_thm3 : convexAdjEnergy G₁ 0 =
      2 * Real.sqrt (convexAdjEnergyVar G₁ 0 * (Fintype.card (Fin 3 ⊕ Fin 3) : ℝ)) *
        (Real.sqrt (s0₁ * slast₁) / (s0₁ + slast₁)) := by
    refine (thm_3_convexAdjEnergy_eq_spectrum_general G₁ (by decide) (by omega) le_rfl
      zero_lt_one).mpr ?_
    right; left
    refine ⟨2, isRegularOfDegree_conv hg1_reg, le_rfl, 2, 0, 0, 4, by decide, by decide,
      by decide, rfl, rfl, ?_⟩
    rw [hg1_spec]
    norm_num
  have hg1_E : convexAdjEnergy G₁ 0 = 8 := by
    rw [convexAdjEnergy_eq_sum_spec, hg1_spec, hg1_mean]
    norm_num
  have hk2_m : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by decide
  have hk1_m : #(⊤ : SimpleGraph (Fin 1)).edgeFinset = 0 := by decide
  have hg2_m : #G₂.edgeFinset = 1 := by rw [card_edgeFinset_sum, hk2_m, hk1_m]
  have hg2_nreg : ¬ G₂.IsRegular := by
    rintro ⟨d, hreg⟩
    have hd := (hreg (Sum.inl 0)).trans (hreg (Sum.inr 0)).symm
    rw [degree_sum_inl, degree_sum_inr, IsRegularOfDegree.top.degree_eq,
      IsRegularOfDegree.top.degree_eq] at hd
    norm_num at hd
  have hg2_spec : G₂.convexAdjSpectrum (1 / 2) =
      {(1 : ℝ)} + Multiset.replicate 2 (0 : ℝ) := by
    rw [convexAdjSpectrum_sum, lemma_1_convexAdjSpectrum_top (V := Fin 2) (1 / 2),
      lemma_1_convexAdjSpectrum_top (V := Fin 1) (1 / 2)]
    norm_num
    ext x
    simp only [Multiset.count_cons, Multiset.count_singleton]
    split_ifs <;> omega
  have hg2_mean : convexAdjMean G₂ (1 / 2) = 1 / 3 := by
    rw [convexAdjMean_def, hg2_m]; norm_num
  have hg2_tofin : (G₂.convexAdjSpectrum (1 / 2)).toFinset = {1, 0} := by
    rw [hg2_spec]
    ext x
    simp
  have hg2_thm3 : convexAdjEnergy G₂ (1 / 2) =
      2 * Real.sqrt (convexAdjEnergyVar G₂ (1 / 2) * (Fintype.card (Fin 2 ⊕ Fin 1) : ℝ)) *
        (Real.sqrt (s0₂ * slast₂) / (s0₂ + slast₂)) := by
    refine (thm_3_convexAdjEnergy_eq_spectrum_general G₂ (by decide) (by omega)
      (by norm_num) (by norm_num)).mpr ?_
    right; right
    refine ⟨not_isRegular_conv hg2_nreg, 2 / 3, 1 / 3, 1, 0, 0, 2, le_rfl, by decide, ?_,
      by norm_num, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
    · rw [hg2_m]; norm_num
    · rw [hg2_spec, hg2_mean]; norm_num
  have hg2_E : convexAdjEnergy G₂ (1 / 2) = 4 / 3 := by
    rw [convexAdjEnergy_eq_sum_spec, hg2_spec, hg2_mean]
    norm_num
  refine ⟨⟨by decide, by omega, hg1_thm3, hg1_E, hg1_nreg1, by rw [hg1_m]; decide, hg1_tofin,
      ?_, ?_⟩,
    ⟨by decide, by omega, hg2_thm3, hg2_E, hg2_nreg, hg2_tofin, hg2_mean, ?_⟩⟩
  · rw [hg1_spec]; norm_num
  · rw [hg1_spec]; norm_num
  · rw [hg2_spec]; norm_num

/-- Disproof of the sufficiency of the four-eigenvalue deviation condition `(ii)` for
Oboudi–AM-GM equality: on the connected path `pathGraph 4` at `α = 0`, the four distinct
eigenvalues are $\pm \varphi, \pm \varphi^{-1}$ with $h = \varphi > 3/2 = 2m/n$, yet equality fails
strictly because $y = 6 \ne 4 = n s_0 s_3$. -/
theorem counterexample_thm_3_connected_p4 :
    let G := pathGraph 4
    let h : ℝ := (1 + Real.sqrt 5) / 2
    let k : ℝ := (Real.sqrt 5 - 1) / 2
    let s0 := sortedConvexAdjAbsDev G 0 ⟨0, by decide⟩
    let slast := sortedConvexAdjAbsDev G 0 ⟨Fintype.card (Fin 4) - 1, by decide⟩
    G.Connected ∧ 2 ≤ Fintype.card (Fin 4) ∧ 1 ≤ #G.edgeFinset ∧
      0 < k ∧ k < h ∧
      2 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 4) : ℝ) * (1 - 0) < h ∧
      convexAdjMean G 0 = 0 ∧
      (G.convexAdjSpectrum 0).toFinset = {0 + h, 0 - h, 0 + k, 0 - k} ∧
      convexAdjEnergyVar G 0 = 6 ∧
      (Fintype.card (Fin 4) : ℝ) * s0 * slast = 4 ∧
      2 * Real.sqrt (convexAdjEnergyVar G 0 * (Fintype.card (Fin 4) : ℝ)) *
          (Real.sqrt (s0 * slast) / (s0 + slast)) < convexAdjEnergy G 0 := by
  intro G h k s0 slast
  have hsqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hk_pos : 0 < k := by dsimp [k]; linarith
  have hkh : k < h := by dsimp [h, k]; linarith
  have hh_pos : 0 < h := hk_pos.trans hkh
  have hh_gt : 3 / 2 < h := by dsimp [h]; linarith
  have h0 : G.neighborFinset 0 = {1} := by
    ext x; fin_cases x <;> simp [G, mem_neighborFinset, pathGraph_adj]
  have h1 : G.neighborFinset 1 = {0, 2} := by
    ext x; fin_cases x <;> simp [G, mem_neighborFinset, pathGraph_adj]
  have h2 : G.neighborFinset 2 = {1, 3} := by
    ext x; fin_cases x <;> simp [G, mem_neighborFinset, pathGraph_adj]
  have h3 : G.neighborFinset 3 = {2} := by
    ext x; fin_cases x <;> simp [G, mem_neighborFinset, pathGraph_adj]
  have hd0 : G.degree 0 = 1 := by rw [← card_neighborFinset_eq_degree, h0]; decide
  have hd1 : G.degree 1 = 2 := by rw [← card_neighborFinset_eq_degree, h1]; decide
  have hd2 : G.degree 2 = 2 := by rw [← card_neighborFinset_eq_degree, h2]; decide
  have hd3 : G.degree 3 = 1 := by rw [← card_neighborFinset_eq_degree, h3]; decide
  have hm : #G.edgeFinset = 3 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3] at hsum; omega
  have hy : convexAdjEnergyVar G 0 = 6 := by
    rw [convexAdjEnergyVar_def, hm]; norm_num
  have hcp_p4 : G.convexAdjCharpoly 0 =
      (Polynomial.X - Polynomial.C h) * (Polynomial.X - Polynomial.C (-h)) *
        (Polynomial.X - Polynomial.C k) * (Polynomial.X - Polynomial.C (-k)) := by
    rw [convexAdjCharpoly_def, convexAdjMatrix_zero]
    have hp4 : ((pathGraph 4).adjMatrix ℝ).charpoly =
        Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
      rw [charpoly_adjMatrix_pathGraph_add_two ℝ 2, charpoly_adjMatrix_pathGraph_add_two ℝ 1,
        charpoly_adjMatrix_pathGraph_add_two ℝ 0, charpoly_adjMatrix_pathGraph_one,
        charpoly_adjMatrix_pathGraph_zero]
      ring
    rw [hp4]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsum_sq : h ^ 2 + k ^ 2 = 3 := by dsimp [h, k]; linear_combination 1 / 2 * hsq5
    have hprod_sq : h ^ 2 * k ^ 2 = 1 := by
      have hhk : h * k = 1 := by dsimp [h, k]; linear_combination 1 / 4 * hsq5
      rw [← mul_pow, hhk, one_pow]
    calc Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1
        = Polynomial.X ^ 4 - Polynomial.C (h ^ 2 + k ^ 2) * Polynomial.X ^ 2 +
            Polynomial.C (h ^ 2 * k ^ 2) := by
          rw [hsum_sq, hprod_sq, map_ofNat, map_one]
      _ = (Polynomial.X ^ 2 - Polynomial.C (h ^ 2)) *
            (Polynomial.X ^ 2 - Polynomial.C (k ^ 2)) := by
          rw [map_add, map_mul]; ring
      _ = (Polynomial.X - Polynomial.C h) * (Polynomial.X - Polynomial.C (-h)) *
            (Polynomial.X - Polynomial.C k) * (Polynomial.X - Polynomial.C (-k)) := by
          simp only [sq, map_mul, map_neg]; ring
  have hspec : G.convexAdjSpectrum 0 = {h, -h, k, -k} := by
    have h1 := Polynomial.X_sub_C_ne_zero h
    have h2 := Polynomial.X_sub_C_ne_zero (-h)
    have h3 := Polynomial.X_sub_C_ne_zero k
    have h4 := Polynomial.X_sub_C_ne_zero (-k)
    rw [convexAdjSpectrum_def, hcp_p4,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
      Polynomial.roots_mul (mul_ne_zero h1 h2),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]
    ext x; simp [Multiset.insert_eq_cons]
  have hmean : convexAdjMean G 0 = 0 := by rw [convexAdjMean_def]; ring
  have hs0_val : s0 = h := by
    have hle : ∀ p ∈ G.convexAdjSpectrum 0, |p - convexAdjMean G 0| ≤ h := fun p hp ↦ by
      rw [hspec] at hp
      rw [hmean, sub_zero]
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact le_of_eq (abs_of_pos hh_pos)
      · rw [abs_neg, abs_of_pos hh_pos]
      · rw [abs_of_pos hk_pos]; exact hkh.le
      · rw [abs_neg, abs_of_pos hk_pos]; exact hkh.le
    have hmem : ∃ p ∈ G.convexAdjSpectrum 0, |p - convexAdjMean G 0| = h :=
      ⟨h, by rw [hspec]; simp, by rw [hmean, sub_zero, abs_of_pos hh_pos]⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj⟩ := exists_sortedConvexAdjAbsDev_eq G 0 ⟨0, by decide⟩
      rw [show s0 = sortedConvexAdjAbsDev G 0 ⟨0, Fintype.card_pos⟩ from rfl, hj,
        convexAdjDeviation_def]
      exact hle _ (convexAdjSpectrum_eq_map_univ_sorted G 0 ▸
        Multiset.mem_map_of_mem _ (Finset.mem_univ j))
    · obtain ⟨p, hp, hpeq⟩ := hmem
      rw [convexAdjSpectrum_eq_map_univ_sorted] at hp
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hp
      rw [← hpeq, ← convexAdjDeviation_def]
      exact abs_convexAdjDeviation_le_sortedConvexAdjAbsDev_zero G 0 j
  have hslast_val : slast = k := by
    have hge : ∀ p ∈ G.convexAdjSpectrum 0, k ≤ |p - convexAdjMean G 0| := fun p hp ↦ by
      rw [hspec] at hp
      rw [hmean, sub_zero]
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · rw [abs_of_pos hh_pos]; exact hkh.le
      · rw [abs_neg, abs_of_pos hh_pos]; exact hkh.le
      · exact le_of_eq (abs_of_pos hk_pos).symm
      · rw [abs_neg]; exact le_of_eq (abs_of_pos hk_pos).symm
    have hmem : ∃ p ∈ G.convexAdjSpectrum 0, |p - convexAdjMean G 0| = k :=
      ⟨k, by rw [hspec]; simp, by rw [hmean, sub_zero, abs_of_pos hk_pos]⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨p, hp, hpeq⟩ := hmem
      rw [convexAdjSpectrum_eq_map_univ_sorted] at hp
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hp
      rw [← hpeq, ← convexAdjDeviation_def]
      exact sortedConvexAdjAbsDev_last_le_abs_convexAdjDeviation G 0 j
    · obtain ⟨j, hj⟩ := exists_sortedConvexAdjAbsDev_eq G 0 ⟨3, by decide⟩
      rw [show slast = sortedConvexAdjAbsDev G 0 ⟨3, by decide⟩ from rfl, hj,
        convexAdjDeviation_def]
      exact hge _ (convexAdjSpectrum_eq_map_univ_sorted G 0 ▸
        Multiset.mem_map_of_mem _ (Finset.mem_univ j))
  have hprod_sk : s0 * slast = 1 := by
    rw [hs0_val, hslast_val]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp [h, k]; linear_combination 1 / 4 * hsq5
  have hsum_sk : s0 + slast = Real.sqrt 5 := by
    rw [hs0_val, hslast_val]; dsimp [h, k]; ring
  have hE : convexAdjEnergy G 0 = 2 * Real.sqrt 5 := by
    rw [convexAdjEnergy_eq_sum_spec, hspec, hmean]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, sub_zero, abs_neg]
    rw [abs_of_pos hh_pos, abs_of_pos hk_pos]
    dsimp [h, k]; ring
  have hlt : 2 * Real.sqrt (convexAdjEnergyVar G 0 * (Fintype.card (Fin 4) : ℝ)) *
      (Real.sqrt (s0 * slast) / (s0 + slast)) < convexAdjEnergy G 0 := by
    rw [hy, Fintype.card_fin, Nat.cast_ofNat, hprod_sk, hsum_sk, hE, Real.sqrt_one, one_div]
    have hsq_lt : (2 * Real.sqrt (6 * 4) * (Real.sqrt 5)⁻¹) ^ 2 < (2 * Real.sqrt 5) ^ 2 := by
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (6 * 4 : ℝ), Real.sqrt_nonneg (5 : ℝ),
      inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))]
  refine ⟨connected_pathGraph_add_one 3, by decide, by omega, hk_pos, hkh, ?_, hmean,
    ?_, hy, ?_, hlt⟩
  · rw [hm, Fintype.card_fin]; norm_num; exact hh_gt
  · ext x; simp [hspec]
  · rw [Fintype.card_fin, mul_assoc, hprod_sk]; norm_num

/-- Disproof of the unscaled non-regular zero-minimal-deviation lower bound missing $\alpha^2$: on
`starGraph (0 : Fin 13)` at `α = 0`, $s_{12} = 0$, yet the unscaled formula without $\alpha^2$
exceeds the true energy $4\sqrt{3} < 169 / 24$. -/
theorem counterexample_cor_thm_4_missing_alpha_sq :
    let G := starGraph (0 : Fin 13)
    G.Connected ∧ ¬ G.IsRegular ∧ 2 ≤ Fintype.card (Fin 13) ∧
      sortedConvexAdjAbsDev G 0 ⟨12, by decide⟩ = 0 ∧
      convexAdjEnergy G 0 = 4 * Real.sqrt 3 ∧
      ((1 - (0 : ℝ)) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
          ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2) /
        ((G.maxDegree : ℝ) - convexAdjMean G 0) = 169 / 24 ∧
      convexAdjEnergy G 0 <
        ((1 - (0 : ℝ)) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
          ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2) /
        ((G.maxDegree : ℝ) - convexAdjMean G 0) := by
  intro G
  have hdeg0 : G.degree 0 = 12 := by
    rw [degree_starGraph_center, Fintype.card_fin]
  have hdeg_ne : ∀ v : Fin 13, v ≠ 0 → G.degree v = 1 :=
    fun _ hv ↦ degree_starGraph_of_ne_center hv
  have hnreg : ¬ G.IsRegular := by
    rintro ⟨d, hreg⟩
    have h01 := (hreg 0).trans (hreg 1).symm
    rw [hdeg0, hdeg_ne 1 (by decide)] at h01
    omega
  have hm : #G.edgeFinset = 12 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    rw [← Finset.add_sum_erase Finset.univ (fun v : Fin 13 ↦ G.degree v) (Finset.mem_univ 0),
      hdeg0] at hsum
    have htail : ∑ v ∈ Finset.univ.erase (0 : Fin 13), G.degree v = 12 := by
      rw [Finset.sum_congr rfl fun v hv ↦ hdeg_ne v (Finset.mem_erase.mp hv).1,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      decide
    omega
  have hmax : G.maxDegree = 12 := by
    refine le_antisymm (G.maxDegree_le_of_forall_degree_le 12 fun v ↦ ?_)
      (hdeg0.symm.trans_le (G.degree_le_maxDegree 0))
    by_cases hv : v = 0
    · subst hv; rw [hdeg0]
    · rw [hdeg_ne v hv]; omega
  have hmin : G.minDegree = 1 := by
    refine le_antisymm (hdeg_ne 1 (by decide) ▸ G.minDegree_le_degree 1)
      (G.le_minDegree_of_forall_le_degree 1 fun v ↦ ?_)
    by_cases hv : v = 0
    · subst hv; rw [hdeg0]; omega
    · rw [hdeg_ne v hv]
  have hspec : G.convexAdjSpectrum 0 =
      {2 * Real.sqrt 3, -(2 * Real.sqrt 3)} + Multiset.replicate 11 (0 : ℝ) := by
    have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (sq_nonneg 2),
        Real.sqrt_sq (by norm_num)]
    rw [convexAdjSpectrum_starGraph_zero (by decide) (0 : Fin 13), Fintype.card_fin]
    norm_num
    rw [h12]
  have hmean : convexAdjMean G 0 = 0 := by rw [convexAdjMean_def]; ring
  have hslast : sortedConvexAdjAbsDev G 0 ⟨12, by decide⟩ = 0 := by
    have h0mem : (0 : ℝ) ∈ G.convexAdjSpectrum 0 := by
      rw [hspec]; simp
    rw [convexAdjSpectrum_eq_map_univ_sorted] at h0mem
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp h0mem
    have hle := sortedConvexAdjAbsDev_last_le_abs_convexAdjDeviation G 0 j
    rw [convexAdjDeviation_def, hj, hmean, sub_zero, abs_zero] at hle
    have hidx : (⟨Fintype.card (Fin 13) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
        Fin (Fintype.card (Fin 13))) = ⟨12, by decide⟩ := Fin.ext (by simp)
    rw [hidx] at hle
    exact le_antisymm hle (sortedConvexAdjAbsDev_nonneg G 0 _)
  have hE : convexAdjEnergy G 0 = 4 * Real.sqrt 3 := by
    rw [convexAdjEnergy_eq_sum_spec, hspec, hmean]
    simp only [Multiset.insert_eq_cons, Multiset.map_add, Multiset.map_cons,
      Multiset.map_singleton, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_cons,
      Multiset.sum_singleton, Multiset.sum_replicate, nsmul_eq_mul, sub_zero, abs_zero, mul_zero,
      add_zero, abs_neg,
      abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)))]
    ring
  have hrhs : ((1 - (0 : ℝ)) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
      ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2) /
      ((G.maxDegree : ℝ) - convexAdjMean G 0) = 169 / 24 := by
    rw [hm, hmax, hmin, hmean]
    norm_num
  have hlt : 4 * Real.sqrt 3 < (169 / 24 : ℝ) := by
    have hsq : Real.sqrt 3 < 169 / 96 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  refine ⟨connected_starGraph 0, hnreg, by decide, hslast, hE, hrhs, ?_⟩
  rw [hE, hrhs]
  exact hlt

/-- Disproof of the $\alpha^2$-repaired non-regular zero-minimal-deviation bound using
$\Delta - \bar{p}$ in the denominator: on `cliquePendantGraph` ($K_{12} + v_0(5)$ on `Fin 13`)
at `α = 13 / 14`, we have $s_{12} = 0$, yet `convexAdjEnergy G (13 / 14) < 79 / 7 < 8565 / 728`.
-/
theorem counterexample_cor_thm_4_nonregular_bound :
    let G := cliquePendantGraph
    let α : ℝ := 13 / 14
    G.Connected ∧ ¬ G.IsRegular ∧ 2 ≤ Fintype.card (Fin 13) ∧
      sortedConvexAdjAbsDev G α ⟨12, by decide⟩ = 0 ∧
      ((1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
          α ^ 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2) /
        ((G.maxDegree : ℝ) - convexAdjMean G α) = 8565 / 728 ∧
      convexAdjEnergy G α <
        ((1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
          α ^ 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2) /
        ((G.maxDegree : ℝ) - convexAdjMean G α) := by
  intro G α
  have hconn : G.Connected := by
    have hr0 : ∀ v : Fin 13, G.Reachable 0 v := fun v ↦ by
      by_cases hv0 : v = 0
      · subst hv0; exact Reachable.refl 0
      · refine Adj.reachable ((cliquePendantGraph_adj 0 v).mpr ⟨Ne.symm hv0, ?_⟩)
        by_cases hv12 : v.1 < 12
        · exact Or.inl ⟨by decide, hv12⟩
        · exact Or.inr (Or.inr ⟨by have := v.isLt; omega, by decide⟩)
    exact ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩
  have hnbr_lt5 : ∀ u : Fin 13, u.1 < 5 → G.neighborFinset u = Finset.univ.erase u := by
    intro u hu
    ext v
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun ⟨huv, _⟩ ↦ huv.symm, fun hvu ↦ ⟨hvu.symm, ?_⟩⟩
    by_cases hv12 : v.1 < 12
    · exact Or.inl ⟨by omega, hv12⟩
    · have hv_eq : v.1 = 12 := by have := v.isLt; omega
      exact Or.inr (Or.inr ⟨hv_eq, hu⟩)
  have hnbr_mid : ∀ u : Fin 13, 5 ≤ u.1 → u.1 < 12 →
      G.neighborFinset u = (Finset.univ.erase u).erase 12 := by
    intro u hu5 hu12
    ext v
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨huv, ⟨_, hv12_lt⟩ | ⟨hu12', _⟩ | ⟨_, hu5'⟩⟩
      · refine ⟨fun hv12 ↦ ?_, huv.symm⟩
        rw [hv12] at hv12_lt; exact absurd hv12_lt (by decide)
      · omega
      · omega
    · rintro ⟨hv12, hvu⟩
      have hv12_lt : v.1 < 12 := by
        have := v.isLt
        have : v.1 ≠ 12 := fun h ↦ hv12 (Fin.ext h)
        omega
      exact ⟨hvu.symm, Or.inl ⟨hu12, hv12_lt⟩⟩
  have hnbr_12 : G.neighborFinset 12 = Finset.univ.filter (fun v : Fin 13 ↦ v.1 < 5) := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨h12, _⟩ | ⟨_, hv5⟩ | ⟨_, h12⟩⟩
      · exact absurd h12 (by decide)
      · exact hv5
      · exact absurd h12 (by decide)
    · intro hv5
      exact ⟨fun h ↦ by subst h; exact absurd hv5 (by decide), Or.inr (Or.inl ⟨rfl, hv5⟩)⟩
  have hdeg_lt5 : ∀ u : Fin 13, u.1 < 5 → G.degree u = 12 := fun u hu ↦ by
    rw [← G.card_neighborFinset_eq_degree, hnbr_lt5 u hu,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  have hdeg_mid : ∀ u : Fin 13, 5 ≤ u.1 → u.1 < 12 → G.degree u = 11 := fun u hu5 hu12 ↦ by
    have h12ne : (12 : Fin 13) ≠ u := fun h ↦ by rw [← h] at hu12; exact absurd hu12 (by decide)
    rw [← G.card_neighborFinset_eq_degree, hnbr_mid u hu5 hu12,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12ne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  have hdeg_12 : G.degree (12 : Fin 13) = 5 := by
    rw [← G.card_neighborFinset_eq_degree, hnbr_12]
    decide
  have hdeg_eq : ∀ u : Fin 13,
      G.degree u = if u.1 < 5 then 12 else if u.1 < 12 then 11 else 5 := fun u ↦ by
    by_cases h5 : u.1 < 5
    · simp [h5, hdeg_lt5 u h5]
    · by_cases h12 : u.1 < 12
      · simp [h5, h12, hdeg_mid u (by omega) h12]
      · have hu12 : u = 12 := Fin.ext (by have := u.isLt; omega)
        subst hu12; simp [hdeg_12]
  have hnreg : ¬ G.IsRegular := by
    rintro ⟨d, hreg⟩
    have h012 := (hreg 0).trans (hreg 12).symm
    rw [hdeg_lt5 0 (by decide), hdeg_12] at h012
    omega
  have hm : #G.edgeFinset = 71 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hcalc : ∑ u : Fin 13, G.degree u = 142 := by
      simp_rw [hdeg_eq]
      decide
    omega
  have hmax : G.maxDegree = 12 := by
    refine le_antisymm (G.maxDegree_le_of_forall_degree_le 12 fun v ↦ ?_)
      (hdeg_lt5 0 (by decide) ▸ G.degree_le_maxDegree 0)
    rw [hdeg_eq]; split_ifs <;> omega
  have hmin : G.minDegree = 5 := by
    refine le_antisymm (hdeg_12 ▸ G.minDegree_le_degree 12)
      (G.le_minDegree_of_forall_le_degree 5 fun v ↦ ?_)
    rw [hdeg_eq]; split_ifs <;> omega
  let p : Fin 3 → ℕ := ![5, 7, 1]
  have hp : ∀ i : Fin 3, 1 ≤ p i := fun i ↦ by fin_cases i <;> decide
  let blockEquiv : (Σ i : Fin 3, Fin (p i)) ≃ Fin 13 :=
    { toFun := fun x ↦
        if hi0 : x.1 = 0 then
          ⟨x.2.1, by
            have hpi : p x.1 = 5 := by rw [hi0]; rfl
            have := x.2.isLt; omega⟩
        else if hi1 : x.1 = 1 then
          ⟨5 + x.2.1, by
            have hpi : p x.1 = 7 := by rw [hi1]; rfl
            have := x.2.isLt; omega⟩
        else ⟨12, by decide⟩
      invFun := fun v ↦
        if h5 : v.1 < 5 then ⟨0, ⟨v.1, by simpa [p]⟩⟩
        else if h12 : v.1 < 12 then ⟨1, ⟨v.1 - 5, by simp [p]; omega⟩⟩
        else ⟨2, ⟨0, by decide⟩⟩
      left_inv := fun ⟨i, a⟩ ↦ by
        fin_cases i
        · have ha : a.1 < 5 := a.isLt
          simp [ha]
        · have ha : a.1 < 7 := a.isLt
          simp [show ¬ (5 + a.1 < 5) by omega, show 5 + a.1 < 12 by omega]
        · fin_cases a; rfl
      right_inv := fun v ↦ by
        dsimp only
        by_cases h5 : v.1 < 5
        · rw [dite_eq_left h5]; dsimp only; rw [dite_eq_left rfl]
        · by_cases h12 : v.1 < 12
          · rw [dite_eq_right h5, dite_eq_left h12]; dsimp only
            rw [dite_eq_right (show (1 : Fin 3) ≠ 0 from by decide), dite_eq_left rfl]
            ext; dsimp only; omega
          · have hv12 : v.1 = 12 := by have := v.isLt; omega
            rw [dite_eq_right h5, dite_eq_right h12]; dsimp only
            rw [dite_eq_right (show (2 : Fin 3) ≠ 0 from by decide),
              dite_eq_right (show (2 : Fin 3) ≠ 1 from by decide)]
            exact Fin.ext hv12.symm }
  let d : Fin 3 → ℝ := ![α * 12, α * 11, α * 5]
  let c : Fin 3 → ℝ := ![1 - α, 1 - α, 0]
  let b : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 - α
      else 0
  let M : Matrix (Σ i : Fin 3, Fin (p i)) (Σ i : Fin 3, Fin (p i)) ℝ :=
    Matrix.diagonal (fun u ↦ d u.1) + Matrix.blockEquitableMatrix p c b
  have hM_re : (G.convexAdjMatrix α).reindex blockEquiv.symm blockEquiv.symm = M := by
    ext u v
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Equiv.symm_symm]
    by_cases huv : u = v
    · subst huv
      rcases u with ⟨i, a⟩
      fin_cases i
      · have ha : a.1 < 5 := a.isLt
        have hd : G.degree (blockEquiv ⟨0, a⟩) = 12 := hdeg_lt5 _ (by simp [blockEquiv, ha])
        simp [M, hd, d]
      · have ha : a.1 < 7 := a.isLt
        have hd : G.degree (blockEquiv ⟨1, a⟩) = 11 :=
          hdeg_mid _ (by simp [blockEquiv]) (by simp [blockEquiv]; omega)
        simp [M, hd, d]
      · have hd : G.degree (blockEquiv ⟨2, a⟩) = 5 := by dsimp [blockEquiv]; exact hdeg_12
        simp [M, hd, d]
    · have hne : blockEquiv u ≠ blockEquiv v := blockEquiv.injective.ne huv
      rw [G.convexAdjMatrix_apply_ne α hne]
      rcases u with ⟨i, a⟩; rcases v with ⟨j, a'⟩
      fin_cases i <;> fin_cases j
      · have ha : a.1 < 5 := a.isLt; have ha' : a'.1 < 5 := a'.isLt
        have haa' : a ≠ a' := fun h ↦ huv (by subst h; rfl)
        have hadj : G.Adj (blockEquiv ⟨0, a⟩) (blockEquiv ⟨0, a'⟩) :=
          (cliquePendantGraph_adj _ _).mpr ⟨hne, Or.inl ⟨by simp [blockEquiv]; omega,
            by simp [blockEquiv]; omega⟩⟩
        simp [M, hadj, haa', c]
      · have ha : a.1 < 5 := a.isLt; have ha' : a'.1 < 7 := a'.isLt
        have hadj : G.Adj (blockEquiv ⟨0, a⟩) (blockEquiv ⟨1, a'⟩) :=
          (cliquePendantGraph_adj _ _).mpr ⟨hne, Or.inl ⟨by simp [blockEquiv]; omega,
            by simp [blockEquiv]; omega⟩⟩
        simp [M, hadj, b]
      · have ha : a.1 < 5 := a.isLt
        have hadj : G.Adj (blockEquiv ⟨0, a⟩) (blockEquiv ⟨2, a'⟩) :=
          (cliquePendantGraph_adj _ _).mpr ⟨hne, Or.inr (Or.inr ⟨by simp [blockEquiv],
            by simp [blockEquiv]; omega⟩)⟩
        simp [M, hadj, b]
      · have ha : a.1 < 7 := a.isLt; have ha' : a'.1 < 5 := a'.isLt
        have hadj : G.Adj (blockEquiv ⟨1, a⟩) (blockEquiv ⟨0, a'⟩) :=
          (cliquePendantGraph_adj _ _).mpr ⟨hne, Or.inl ⟨by simp [blockEquiv]; omega,
            by simp [blockEquiv]; omega⟩⟩
        simp [M, hadj, b]
      · have ha : a.1 < 7 := a.isLt; have ha' : a'.1 < 7 := a'.isLt
        have haa' : a ≠ a' := fun h ↦ huv (by subst h; rfl)
        have hadj : G.Adj (blockEquiv ⟨1, a⟩) (blockEquiv ⟨1, a'⟩) :=
          (cliquePendantGraph_adj _ _).mpr ⟨hne, Or.inl ⟨by simp [blockEquiv]; omega,
            by simp [blockEquiv]; omega⟩⟩
        simp [M, hadj, haa', c]
      · have ha : a.1 < 7 := a.isLt
        have hnadj : ¬ G.Adj (blockEquiv ⟨1, a⟩) (blockEquiv ⟨2, a'⟩) := by
          rw [cliquePendantGraph_adj]
          rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩⟩
          · exact absurd h (by simp [blockEquiv])
          · exact absurd h (by simp [blockEquiv]; omega)
          · exact absurd h (by simp [blockEquiv])
        simp [M, hnadj, b]
      · have ha' : a'.1 < 5 := a'.isLt
        have hadj : G.Adj (blockEquiv ⟨2, a⟩) (blockEquiv ⟨0, a'⟩) :=
          (cliquePendantGraph_adj _ _).mpr ⟨hne, Or.inr (Or.inl ⟨by simp [blockEquiv],
            by simp [blockEquiv]; omega⟩)⟩
        simp [M, hadj, b]
      · have ha' : a'.1 < 7 := a'.isLt
        have hnadj : ¬ G.Adj (blockEquiv ⟨2, a⟩) (blockEquiv ⟨1, a'⟩) := by
          rw [cliquePendantGraph_adj]
          rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
          · exact absurd h (by simp [blockEquiv])
          · exact absurd h (by simp [blockEquiv])
          · exact absurd h (by simp [blockEquiv])
        simp [M, hnadj, b]
      · exfalso; fin_cases a; fin_cases a'; exact huv rfl
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d + Matrix.blockEquitableQuotient p c b
  have hQ_eval : ∀ x : ℝ, Q.charpoly.eval x =
      (x - 65 / 14) * ((x - 80 / 7) * (x - 149 / 14) - 5 / 28) -
        5 / 196 * (x - 149 / 14) := fun x ↦ by
    rw [Matrix.eval_charpoly, Matrix.det_fin_three]
    simp only [Q, Matrix.sub_apply, Matrix.scalar_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.blockEquitableQuotient_apply]
    norm_num [p, d, c, b, α]
    ring
  have hQ_at_92 : Q.charpoly.eval (9 / 2) < 0 := by rw [hQ_eval]; norm_num
  have hQ_at_717 : 0 < Q.charpoly.eval (71 / 7) := by rw [hQ_eval]; norm_num
  have hQ_at_15514 : Q.charpoly.eval (155 / 14) < 0 := by rw [hQ_eval]; norm_num
  have hQ_at_12 : 0 < Q.charpoly.eval 12 := by rw [hQ_eval]; norm_num
  obtain ⟨lam3, hlam3_mem, hlam3_root⟩ :=
    intermediate_value_Ioo (by norm_num : (9 / 2 : ℝ) ≤ 71 / 7)
      Q.charpoly.continuous.continuousOn ⟨hQ_at_92, hQ_at_717⟩
  obtain ⟨lam2, hlam2_mem, hlam2_root⟩ :=
    intermediate_value_Ioo' (by norm_num : (71 / 7 : ℝ) ≤ 155 / 14)
      Q.charpoly.continuous.continuousOn ⟨hQ_at_15514, hQ_at_717⟩
  obtain ⟨lam1, hlam1_mem, hlam1_root⟩ :=
    intermediate_value_Ioo (by norm_num : (155 / 14 : ℝ) ≤ 12)
      Q.charpoly.continuous.continuousOn ⟨hQ_at_15514, hQ_at_12⟩
  have h32 : lam3 < lam2 := hlam3_mem.2.trans hlam2_mem.1
  have h21 : lam2 < lam1 := hlam2_mem.2.trans hlam1_mem.1
  have h31 : lam3 < lam1 := h32.trans h21
  have hQ_roots : Q.charpoly.roots = {lam1, lam2, lam3} := by
    let S : Finset ℝ := {lam1, lam2, lam3}
    have hcardS : S.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h21.ne', h31.ne']),
        Finset.card_pair h32.ne']
    have hrootsS : Q.charpoly.roots = S.val := by
      refine Polynomial.roots_eq_of_degree_eq_card (fun x hx ↦ ?_) ?_
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hcardS, Polynomial.degree_eq_natDegree Q.charpoly_monic.ne_zero,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [hrootsS]
    dsimp only [S]
    rw [Finset.insert_val_of_notMem (by simp [h21.ne', h31.ne']),
      Finset.insert_val_of_notMem (by simp [h32.ne']), Finset.singleton_val]
    simp only [Multiset.insert_eq_cons]
  have hcp_G : G.convexAdjCharpoly α =
      Q.charpoly * ((Polynomial.X - Polynomial.C (155 / 14 : ℝ)) ^ 4 *
        (Polynomial.X - Polynomial.C (71 / 7 : ℝ)) ^ 6) := by
    rw [convexAdjCharpoly_def, ← Matrix.charpoly_reindex blockEquiv.symm _, hM_re,
      charpoly_diag_add_blockEquitableMatrix p hp d c b, Fin.prod_univ_three]
    have h0 : d 0 - c 0 = 155 / 14 := by dsimp [d, c, α]; norm_num
    have h1 : d 1 - c 1 = 71 / 7 := by dsimp [d, c, α]; norm_num
    have hp0 : p 0 - 1 = 4 := by decide
    have hp1 : p 1 - 1 = 6 := by decide
    have hp2 : p 2 - 1 = 0 := by decide
    rw [h0, h1, hp0, hp1, hp2, pow_zero, mul_one]
  have hspec : G.convexAdjSpectrum α =
      {lam1, lam2, lam3} + Multiset.replicate 4 (155 / 14 : ℝ) +
        Multiset.replicate 6 (71 / 7 : ℝ) := by
    have hq_nz : Q.charpoly ≠ 0 := Q.charpoly_monic.ne_zero
    have hf1 : (Polynomial.X - Polynomial.C (155 / 14 : ℝ)) ^ 4 ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    have hf2 : (Polynomial.X - Polynomial.C (71 / 7 : ℝ)) ^ 6 ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    rw [convexAdjSpectrum_def, hcp_G,
      Polynomial.roots_mul (mul_ne_zero hq_nz (mul_ne_zero hf1 hf2)),
      Polynomial.roots_mul (mul_ne_zero hf1 hf2), Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
      Multiset.nsmul_singleton, hQ_roots, add_assoc]
  have hmean : convexAdjMean G α = 71 / 7 := by
    rw [convexAdjMean_def, hm, Fintype.card_fin]; dsimp [α]; norm_num
  have hslast : sortedConvexAdjAbsDev G α ⟨12, by decide⟩ = 0 := by
    have hmem : (71 / 7 : ℝ) ∈ G.convexAdjSpectrum α := by
      rw [hspec]; simp
    rw [convexAdjSpectrum_eq_map_univ_sorted] at hmem
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
    have hle := sortedConvexAdjAbsDev_last_le_abs_convexAdjDeviation G α j
    rw [convexAdjDeviation_def, hj, hmean, sub_self, abs_zero] at hle
    have hidx : (⟨Fintype.card (Fin 13) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
        Fin (Fintype.card (Fin 13))) = ⟨12, by decide⟩ := Fin.ext (by simp)
    rw [hidx] at hle
    exact le_antisymm hle (sortedConvexAdjAbsDev_nonneg G α _)
  have htr_dev :
      (lam1 - 71 / 7) + (lam2 - 71 / 7) + (lam3 - 71 / 7) + 4 * (155 / 14 - 71 / 7) = 0 := by
    have hsum0 := lemma_2_sum_deviation_eq_zero G α
    have hmap : ((G.convexAdjSpectrum α).map fun x ↦ x - 71 / 7).sum =
        ∑ i : Fin (Fintype.card (Fin 13)), convexAdjDeviation G α i := by
      rw [convexAdjSpectrum_eq_map_univ_sorted, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
      simp_rw [convexAdjDeviation_def, hmean]
      rfl
    rw [← hmap, hspec] at hsum0
    simp only [Multiset.insert_eq_cons, Multiset.map_add, Multiset.map_cons,
      Multiset.map_singleton, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_cons,
      Multiset.sum_singleton, Multiset.sum_replicate, nsmul_eq_mul] at hsum0
    linarith
  have hE_eq : convexAdjEnergy G α = 2 * (71 / 7 - lam3) := by
    rw [convexAdjEnergy_eq_sum_spec, hspec, hmean]
    simp only [Multiset.insert_eq_cons, Multiset.map_add, Multiset.map_cons,
      Multiset.map_singleton, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_cons,
      Multiset.sum_singleton, Multiset.sum_replicate, nsmul_eq_mul, sub_self, abs_zero, mul_zero,
      add_zero]
    rw [abs_of_pos (by linarith [hlam1_mem.1] : 0 < lam1 - 71 / 7),
      abs_of_pos (by linarith [hlam2_mem.1] : 0 < lam2 - 71 / 7),
      abs_of_neg (by linarith [hlam3_mem.2] : lam3 - 71 / 7 < 0),
      abs_of_pos (by norm_num : (0 : ℝ) < 155 / 14 - 71 / 7)]
    linarith
  have hrhs : ((1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
      α ^ 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2) /
      ((G.maxDegree : ℝ) - convexAdjMean G α) = 8565 / 728 := by
    rw [hm, hmax, hmin, hmean]; dsimp [α]; norm_num
  refine ⟨hconn, hnreg, by decide, hslast, hrhs, ?_⟩
  rw [hrhs, hE_eq]
  linarith [hlam3_mem.1]

end Section4LowerBounds

/-! ### 3. Section 4 Upper-Bound Counterexamples -/

section Section4UpperBounds

/-- Disproof of exclusivity of $K_2$ in the split Cauchy–Schwarz upper bound when $m = 0$:
on `K₁ = (⊤ : SimpleGraph (Fin 1))`, equality holds in both the general and regular bounds for
all $\alpha \in [0, 1)$, yet `K₁` is not isomorphic to `K₂` (`Fin 2`). -/
theorem counterexample_thm_5_empty :
    let G := (⊤ : SimpleGraph (Fin 1))
    G.Connected ∧ G.IsRegular ∧ #G.edgeFinset = 0 ∧
      (∀ α ∈ Set.Ico (0 : ℝ) 1,
        convexAdjEnergy G α =
          Real.sqrt (convexAdjEnergyVar G α / (Fintype.card (Fin 1) : ℝ)) +
            Real.sqrt (((Fintype.card (Fin 1) : ℝ) - 1) *
              (convexAdjEnergyVar G α - convexAdjEnergyVar G α / (Fintype.card (Fin 1) : ℝ))) ∧
        convexAdjEnergy G α =
          (Fintype.card (Fin 1) : ℝ) * (1 - α) *
            Real.sqrt (2 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 1) : ℝ))) ∧
      ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
  intro G
  have hconn : G.Connected := ⟨fun u v ↦ by fin_cases u; fin_cases v; exact Reachable.refl 0⟩
  have hreg : G.IsRegular := IsRegularOfDegree.top.isRegular
  have hm0 : #G.edgeFinset = 0 := by decide
  refine ⟨hconn, hreg, hm0, fun α ⟨hα0, hα1⟩ ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩
  · exact ⟨(thm_5_convexAdjEnergy_eq_iff G hα0 hα1).mpr (Or.inl hm0),
      (cor_thm_5_regular_eq_iff hreg hα0 hα1).mpr (Or.inl hm0)⟩
  · have hc := Fintype.card_congr φ.toEquiv
    simp at hc

/-- Disproof of exclusivity of $K_2$ in the regular Cauchy–Schwarz upper bound without
connectedness: `(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))` (`2K₂`) is $1$-regular
and attains equality for all $\alpha \in [0, 1)$, yet is disconnected and not isomorphic to `K₂`.
-/
theorem counterexample_cor_thm_5_regular_two_k2 :
    let G := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    G.IsRegularOfDegree 1 ∧ G.IsRegular ∧ ¬ G.Connected ∧
      (∀ α ∈ Set.Ico (0 : ℝ) 1,
        convexAdjEnergy G α =
          (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) * (1 - α) *
            Real.sqrt (2 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ)) ∧
        convexAdjEnergy G α = 4 * (1 - α)) ∧
      ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
  intro G
  have hreg1 : G.IsRegularOfDegree 1 := fun x ↦ by
    rcases x with a | a <;> [rw [degree_sum_inl]; rw [degree_sum_inr]] <;>
      simp [IsRegularOfDegree.top.degree_eq]
  have hreg : G.IsRegular := hreg1.isRegular
  have hk2_m : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by decide
  have hm : #G.edgeFinset = 2 := by rw [card_edgeFinset_sum, hk2_m]
  refine ⟨hreg1, hreg, not_connected_sum, fun α ⟨hα0, hα1⟩ ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩
  · have heq := (cor_thm_5_regular_eq_iff (isRegular_conv hreg) hα0 hα1).mpr
      (Or.inr (isRegularOfDegree_conv hreg1))
    refine ⟨heq, ?_⟩
    rw [heq, hm, Fintype.card_sum, Fintype.card_fin]
    norm_num
  · have hc := Fintype.card_congr φ.toEquiv
    simp at hc

end Section4UpperBounds

end Papers.arxiv_2304_00554
