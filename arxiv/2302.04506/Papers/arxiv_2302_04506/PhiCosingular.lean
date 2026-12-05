module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel González, Margot Salas-Brown, "Two
   classes of operators related to the perturbation classes problem", arXiv:2302.04506,
   https://arxiv.org/abs/2302.04506v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04506.Defs
public import PaperLib.Analysis.BanachUniversality.SeparableUniversal

import PaperLib.Analysis.Fredholm.Incomparability
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# The Perturbation Class for Lower Semi-Fredholm Operators and Φ-Cosingular Operators

Formalizes Section 4 of Manuel González and Margot Salas-Brown, *"Two classes of operators related
to the perturbation classes problem"* (`arXiv:2302.04506v1`).

## Main declarations

* `isStrictlyCosingular_subset_phiCosingular`, `phiCosingular_subset_pPhiNeg`, `proposition_4_2`:
  the inclusions $\mathcal{SC}(X, Y) \subseteq \Phi\mathcal{C}(X, Y) \subseteq P\Phi_-(X, Y)$
  between Banach spaces $X$ and $Y$.
* `proposition_4_3`: $\Phi\mathcal{C}(X, Y)$ is norm-closed in $\mathcal{L}(X, Y)$.
* `theorem_4_4_part1`, `theorem_4_4_part2`, `theorem_4_4`: $\Phi\mathcal{C}(X, Y) = P\Phi_-(X, Y)$
  when $X \times X \simeq X$, and $\Phi\mathcal{C}(X, Y) = \mathcal{SC}(X, Y)$ when every closed
  infinite-codimension subspace of $Y$ is contained in a closed infinite-codimension subspace
  isomorphic to a quotient of $X$.
* `corollary_4_5`: $\Phi\mathcal{C}(X, Y) = \mathcal{SC}(X, Y)$ when $Y$ is superprojective and
  $\Phi_-(X, Y) \neq \emptyset$.
* `theorem_4_6`: $P\Phi_-(X, Y) = \mathcal{SC}(X, Y)$ when $X$ surjects onto $X \times X$ and
  every closed infinite-codimension subspace of $Y$ is contained in one isomorphic to a quotient
  of $X$.
* `corollary_4_7_counterexample`, `corollary_4_7_repaired`: refutation of the literal statement
  $\mathcal{SC}(X, Y) = \Phi_-(X, Y)$ on $X = Y = \ell^1(\mathbb{N}, \mathbb{R})$ and the
  repaired equality $P\Phi_-(X, Y) = \mathcal{SC}(X, Y)$ when $Y$ is separable, $X$ surjects
  onto $X \times X$, and $\ell^1(\mathbb{N}, \mathbb{K})$ is isomorphic to a quotient of $X$.
* `proposition_4_8`: surjectivity property of $\Phi\mathcal{C}$ ($KQ \in \Phi\mathcal{C}(Z, Y)$
  with $Q$ surjective implies $K \in \Phi\mathcal{C}(X, Y)$).
* `proposition_4_9_part1`, `proposition_4_9_part2`, `proposition_4_9`: duality between
  $\Phi\mathcal{S}$ and $\Phi\mathcal{C}$ under Banach space transposes.
* `nonvacuity_phiCosingular_lp_two`: joint non-vacuity witnesses on
  $\ell^2(\mathbb{N}, \mathbb{R})$.

## Formalization Notes

* In `arXiv:2302.04506v1`, Section 4, Corollary 4.7 states $\mathcal{SC}(X, Y) = \Phi_-(X, Y)$
  instead of $P\Phi_-(X, Y)$ (and writes a surjection from $X \times X$ onto $X$ instead of
  from $X$ onto $X \times X$). On $X = Y = \ell^1(\mathbb{N}, \mathbb{R})$,
  `corollary_4_7_counterexample` shows that $\mathrm{id}_{\ell^1} \in \Phi_-(\ell^1, \ell^1)
  \setminus \mathcal{SC}(\ell^1, \ell^1)$, while `corollary_4_7_repaired` proves the intended
  identity $P\Phi_-(X, Y) = \mathcal{SC}(X, Y)$.
-/

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_04506

@[expose] public noncomputable section

section Helpers

private lemma norm_copairOp_sub_left_le {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (S₁ S₂ K : X →L[𝕜] Y) :
    ‖copairOp S₁ K - copairOp S₂ K‖ ≤ ‖S₁ - S₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (S₁ - S₂)) fun p ↦ ?_
  have hfst : ‖p.fst‖ ≤ ‖p‖ := by
    rw [WithLp.prod_norm_eq_sup]
    exact le_max_left _ _
  have hsub : (copairOp S₁ K - copairOp S₂ K) p = (S₁ - S₂) p.fst := by
    simp only [sub_apply, copairOp_apply]
    abel
  rw [hsub]
  exact ((S₁ - S₂).le_opNorm p.fst).trans (mul_le_mul_of_nonneg_left hfst (norm_nonneg _))

private lemma hasClosedFiniteCoker_of_comp_surjective {𝕜 A B C : Type*} [RCLike 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
    [NormedAddCommGroup C] [NormedSpace 𝕜 C] [CompleteSpace C]
    {S : B →L[𝕜] C} {Q : A →L[𝕜] B} (hQ : Function.Surjective Q)
    (hSQ : (S.comp Q).HasClosedFiniteCoker) : S.HasClosedFiniteCoker := by
  apply ContinuousLinearMap.HasClosedFiniteCoker.of_cofg_range
  have hrange : (S.comp Q).range = S.range := by
    change LinearMap.range ((S : B →ₗ[𝕜] C) ∘ₗ (Q : A →ₗ[𝕜] B)) = _
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hQ, Submodule.map_top]
  exact hrange ▸ hSQ.finite_coker

private def quotientKerEquivOfSurjective {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (p : E →L[𝕜] F) (hp : Function.Surjective p) :
    (E ⧸ p.ker) ≃L[𝕜] F :=
  have : IsClosed (p.ker : Set E) := p.isClosed_ker
  let pbar : (E ⧸ p.ker) →L[𝕜] F := p.ker.liftQL p le_rfl
  ContinuousLinearEquiv.ofBijective pbar
    (by
      rw [LinearMap.ker_eq_bot']
      intro q hx
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective p.ker q
      exact (Submodule.Quotient.mk_eq_zero p.ker).mpr hx)
    (by
      rw [LinearMap.range_eq_top]
      intro y
      obtain ⟨x, rfl⟩ := hp y
      exact ⟨Submodule.Quotient.mk x, rfl⟩)

private lemma exists_finiteDimensional_isCompl_of_le {𝕜 E : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {A B : Submodule 𝕜 E} (hAB : A ≤ B)
    (hcofg : (A.comap B.subtype).CoFG) :
    ∃ C : Submodule 𝕜 E, C ≤ B ∧ FiniteDimensional 𝕜 C ∧ Disjoint A C ∧ A ⊔ C = B := by
  obtain ⟨C₀, hC₀⟩ := (A.comap B.subtype).exists_isCompl
  have : FiniteDimensional 𝕜 (B ⧸ (A.comap B.subtype)) := hcofg
  have : FiniteDimensional 𝕜 C₀ := (Submodule.quotientEquivOfIsCompl _ _ hC₀).finiteDimensional
  have hC_fin : FiniteDimensional 𝕜 (C₀.map B.subtype) :=
    Module.Finite.equiv (C₀.equivMapOfInjective B.subtype B.subtype_injective)
  refine ⟨C₀.map B.subtype, Submodule.map_subtype_le B C₀, hC_fin, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x hxA ⟨y, hyC₀, rfl⟩
    have hy0 : y = 0 := Submodule.disjoint_def.mp hC₀.disjoint y hxA hyC₀
    simp [hy0]
  · have htop := congrArg (Submodule.map B.subtype) hC₀.sup_eq_top
    have h1 : Submodule.map B.subtype (A.comap B.subtype) = A := by
      ext y
      refine ⟨?_, fun hy ↦ ⟨⟨y, hAB hy⟩, hy, rfl⟩⟩
      rintro ⟨x, hxA, rfl⟩
      exact hxA
    rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype, h1] at htop
    exact htop

private def natSumNatEquivNat : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun n ↦ 2 * n) (fun n ↦ 2 * n + 1)
  invFun k := if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr (k / 2)
  left_inv := by
    rintro (n | n)
    · simp
    · have hmod : (2 * n + 1) % 2 = 1 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp [hmod, hdiv]
  right_inv k := by
    dsimp
    split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega

private def lpEquivProdLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    lp (fun _ : ℕ ↦ 𝕜) p ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p × lp (fun _ : ℕ ↦ 𝕜) p := by
  have hp1 : 1 ≤ p := Fact.out
  have hq1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hq_pos : 0 < p.toReal := zero_lt_one.trans_le hq1
  have heven_mem : ∀ x : lp (fun _ : ℕ ↦ 𝕜) p, Memℓp (fun n : ℕ ↦ x (2 * n)) p := fun x ↦
    memℓp_gen (((lp.memℓp x).summable hq_pos).comp_injective fun a b h ↦ by omega)
  have hodd_mem : ∀ x : lp (fun _ : ℕ ↦ 𝕜) p, Memℓp (fun n : ℕ ↦ x (2 * n + 1)) p := fun x ↦
    memℓp_gen (((lp.memℓp x).summable hq_pos).comp_injective fun a b h ↦ by omega)
  let evenCLM : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨fun n ↦ x (2 * n), heven_mem x⟩
        map_add' := fun x y ↦ rfl
        map_smul' := fun c x ↦ rfl }
      1
      fun x ↦ by
        rw [one_mul]
        refine lp.norm_le_of_forall_sum_le hq_pos (norm_nonneg x) fun s ↦ ?_
        have himg : ∑ n ∈ s, ‖x (2 * n)‖ ^ p.toReal =
            ∑ k ∈ s.image (fun n : ℕ ↦ 2 * n), ‖x k‖ ^ p.toReal :=
          (Finset.sum_image (f := fun k : ℕ ↦ ‖x k‖ ^ p.toReal) (g := fun n : ℕ ↦ 2 * n)
            (fun a _ b _ h ↦ by dsimp at h; omega)).symm
        change ∑ n ∈ s, ‖x (2 * n)‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal
        rw [himg]
        exact lp.sum_rpow_le_norm_rpow hq_pos x (s.image (fun n : ℕ ↦ 2 * n))
  let oddCLM : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨fun n ↦ x (2 * n + 1), hodd_mem x⟩
        map_add' := fun x y ↦ rfl
        map_smul' := fun c x ↦ rfl }
      1
      fun x ↦ by
        rw [one_mul]
        refine lp.norm_le_of_forall_sum_le hq_pos (norm_nonneg x) fun s ↦ ?_
        have himg : ∑ n ∈ s, ‖x (2 * n + 1)‖ ^ p.toReal =
            ∑ k ∈ s.image (fun n : ℕ ↦ 2 * n + 1), ‖x k‖ ^ p.toReal :=
          (Finset.sum_image (f := fun k : ℕ ↦ ‖x k‖ ^ p.toReal) (g := fun n : ℕ ↦ 2 * n + 1)
            (fun a _ b _ h ↦ by dsimp at h; omega)).symm
        change ∑ n ∈ s, ‖x (2 * n + 1)‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal
        rw [himg]
        exact lp.sum_rpow_le_norm_rpow hq_pos x (s.image (fun n : ℕ ↦ 2 * n + 1))
  let U : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p × lp (fun _ : ℕ ↦ 𝕜) p :=
    evenCLM.prod oddCLM
  have hmem_inv : ∀ a b : lp (fun _ : ℕ ↦ 𝕜) p,
      Memℓp ((Sum.elim (a : ℕ → 𝕜) (b : ℕ → 𝕜)) ∘ natSumNatEquivNat.symm) p := fun a b ↦ by
    let f : ℕ → 𝕜 := (Sum.elim (a : ℕ → 𝕜) (b : ℕ → 𝕜)) ∘ natSumNatEquivNat.symm
    refine memℓp_gen' (C := ‖a‖ ^ p.toReal + ‖b‖ ^ p.toReal) fun s ↦ ?_
    let t : Finset ℕ := s.image (· / 2)
    have hsub : s ⊆ t.biUnion (fun n ↦ {2 * n, 2 * n + 1}) := fun k hk ↦ by
      rw [Finset.mem_biUnion]
      refine ⟨k / 2, Finset.mem_image_of_mem _ hk, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Set.PairwiseDisjoint (t : Set ℕ) fun n ↦ ({2 * n, 2 * n + 1} : Finset ℕ) :=
      fun m _ n _ hmn ↦ Finset.disjoint_left.mpr fun k hkm hkn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hkm hkn
        omega
    calc ∑ k ∈ s, ‖f k‖ ^ p.toReal
        ≤ ∑ k ∈ t.biUnion (fun n ↦ {2 * n, 2 * n + 1}), ‖f k‖ ^ p.toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ n ∈ t, ∑ k ∈ ({2 * n, 2 * n + 1} : Finset ℕ), ‖f k‖ ^ p.toReal :=
          Finset.sum_biUnion hdisj
      _ = ∑ n ∈ t, (‖a n‖ ^ p.toReal + ‖b n‖ ^ p.toReal) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_pair (by omega)]
          have h1 : f (2 * n) = a n := by
            change (Sum.elim (a : ℕ → 𝕜) (b : ℕ → 𝕜))
              (natSumNatEquivNat.symm (natSumNatEquivNat (Sum.inl n))) = a n
            rw [natSumNatEquivNat.symm_apply_apply]
            rfl
          have h2 : f (2 * n + 1) = b n := by
            change (Sum.elim (a : ℕ → 𝕜) (b : ℕ → 𝕜))
              (natSumNatEquivNat.symm (natSumNatEquivNat (Sum.inr n))) = b n
            rw [natSumNatEquivNat.symm_apply_apply]
            rfl
          rw [h1, h2]
      _ = (∑ n ∈ t, ‖a n‖ ^ p.toReal) + (∑ n ∈ t, ‖b n‖ ^ p.toReal) := Finset.sum_add_distrib
      _ ≤ ‖a‖ ^ p.toReal + ‖b‖ ^ p.toReal :=
          add_le_add (lp.sum_rpow_le_norm_rpow hq_pos a t) (lp.sum_rpow_le_norm_rpow hq_pos b t)
  let invFun : lp (fun _ : ℕ ↦ 𝕜) p × lp (fun _ : ℕ ↦ 𝕜) p → lp (fun _ : ℕ ↦ 𝕜) p :=
    fun q ↦ ⟨(Sum.elim (q.1 : ℕ → 𝕜) (q.2 : ℕ → 𝕜)) ∘ natSumNatEquivNat.symm, hmem_inv q.1 q.2⟩
  let eLin : lp (fun _ : ℕ ↦ 𝕜) p ≃ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p × lp (fun _ : ℕ ↦ 𝕜) p :=
    { toLinearMap := U.toLinearMap
      invFun := invFun
      left_inv := fun x ↦ by
        ext k
        change (Sum.elim (fun n ↦ x (2 * n)) (fun n ↦ x (2 * n + 1)))
          (natSumNatEquivNat.symm k) = x k
        obtain ⟨s, rfl⟩ := natSumNatEquivNat.surjective k
        rw [natSumNatEquivNat.symm_apply_apply]
        rcases s with n | n <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by
        ext n
        · change (Sum.elim (a : ℕ → 𝕜) (b : ℕ → 𝕜))
            (natSumNatEquivNat.symm (natSumNatEquivNat (Sum.inl n))) = a n
          rw [natSumNatEquivNat.symm_apply_apply]
          rfl
        · change (Sum.elim (a : ℕ → 𝕜) (b : ℕ → 𝕜))
            (natSumNatEquivNat.symm (natSumNatEquivNat (Sum.inr n))) = b n
          rw [natSumNatEquivNat.symm_apply_apply]
          rfl }
  exact eLin.toContinuousLinearEquivOfContinuous U.continuous

end Helpers

section PhiCosingularTheory

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Every strictly cosingular operator between Banach spaces is $\Phi$-cosingular. -/
theorem isStrictlyCosingular_subset_phiCosingular [CompleteSpace X] [CompleteSpace Y] :
    {K : X →L[𝕜] Y | K.IsStrictlyCosingular} ⊆ phiCosingular 𝕜 X Y := by
  intro K hK
  rw [mem_phiCosingular_iff]
  intro S hSK
  by_contra hS
  have hS_ncofg : ¬ S.range.CoFG := fun hcofg ↦
    hS (ContinuousLinearMap.HasClosedFiniteCoker.of_cofg_range S hcofg)
  obtain ⟨ε, hε, hball⟩ := ContinuousLinearMap.HasClosedFiniteCoker.exists_pos_norm_sub_lt hSK
  have hN_ex : ∃ N : Submodule 𝕜 Y, IsClosed (N : Set Y) ∧ ¬ N.CoFG ∧ (N ⊔ K.range).CoFG := by
    by_cases hclosed : IsClosed (S.range : Set Y)
    · refine ⟨S.range, hclosed, hS_ncofg, ?_⟩
      rw [← range_copairOp S K]
      exact hSK.finite_coker
    · obtain ⟨B, _, hB_norm, _, hB_ncofg⟩ :=
        S.exists_nuclear_norm_lt_not_cofg_closure hclosed hε
      refine ⟨(S - B).range.topologicalClosure, Submodule.isClosed_topologicalClosure _,
        hB_ncofg, ?_⟩
      have hnorm_lt : ‖copairOp (S - B) K - copairOp S K‖ < ε := by
        refine (norm_copairOp_sub_left_le (S - B) S K).trans_lt ?_
        simpa [sub_sub_cancel_left, norm_neg] using hB_norm
      have hSBK : (copairOp (S - B) K).HasClosedFiniteCoker := (hball _ hnorm_lt).1
      have hSBK_cofg : ((S - B).range ⊔ K.range).CoFG := by
        rw [← range_copairOp (S - B) K]
        exact hSBK.finite_coker
      exact hSBK_cofg.of_le (sup_le_sup_right (Submodule.le_topologicalClosure _) K.range)
  obtain ⟨N, hN_closed, hN_ncofg, hNK_cofg⟩ := hN_ex
  have : FiniteDimensional 𝕜 (Y ⧸ (N ⊔ K.range)) := hNK_cofg
  obtain ⟨W, hW⟩ := (N ⊔ K.range).exists_isCompl
  have : FiniteDimensional 𝕜 W := (Submodule.quotientEquivOfIsCompl _ _ hW).finiteDimensional
  let N₁ : Submodule 𝕜 Y := N ⊔ W
  have hN₁_closed : IsClosed (N₁ : Set Y) := Submodule.isClosed_sup_finiteDimensional N W hN_closed
  have hN₁_ncofg : ¬ N₁.CoFG := fun hN₁_cofg ↦ by
    have : FiniteDimensional 𝕜 (Y ⧸ N₁) := hN₁_cofg
    let f : (Y ⧸ N) →ₗ[𝕜] (Y ⧸ N₁) := Submodule.factor (le_sup_left : N ≤ N₁)
    have hf_surj : Function.Surjective f := Submodule.factor_surjective (le_sup_left : N ≤ N₁)
    have hker_eq : LinearMap.ker f = Submodule.map N.mkQ W := by
      change LinearMap.ker (N.mapQ N₁ LinearMap.id (le_sup_left : N ≤ N₁)) = _
      rw [Submodule.ker_mapQ, Submodule.comap_id, Submodule.map_sup]
      have hNN : Submodule.map N.mkQ N = ⊥ :=
        eq_bot_iff.mpr (by rintro _ ⟨y, hy, rfl⟩; exact (Submodule.Quotient.mk_eq_zero N).mpr hy)
      rw [hNN, bot_sup_eq]
    have : FiniteDimensional 𝕜 (LinearMap.ker f) := by
      rw [hker_eq]
      exact Module.Finite.map W N.mkQ
    have : Module.Finite 𝕜 ((Y ⧸ N) ⧸ LinearMap.ker f) :=
      Module.Finite.equiv (f.quotKerEquivOfSurjective hf_surj).symm
    exact hN_ncofg (Module.Finite.of_submodule_quotient (LinearMap.ker f))
  have hsup_top : K.range ⊔ N₁ = ⊤ := by
    calc K.range ⊔ N₁ = K.range ⊔ (N ⊔ W) := rfl
      _ = (K.range ⊔ N) ⊔ W := (sup_assoc K.range N W).symm
      _ = (N ⊔ K.range) ⊔ W := by rw [sup_comm K.range N]
      _ = ⊤ := hW.sup_eq_top
  exact (K.isStrictlyCosingular_iff_range_sup).mp hK N₁ hN₁_closed hN₁_ncofg hsup_top

/-- Every $\Phi$-cosingular operator between Banach spaces belongs to the lower semi-Fredholm
perturbation class $P\Phi_-(X, Y)$. -/
theorem phiCosingular_subset_pPhiNeg [CompleteSpace X] [CompleteSpace Y] :
    phiCosingular 𝕜 X Y ⊆ pPhiNeg 𝕜 X Y := by
  intro K hK
  rw [mem_pPhiNeg_iff]
  intro T hT
  have hTK : (copairOp T K).HasClosedFiniteCoker := copairOp_hasClosedFiniteCoker_of_left hT
  let E₀ : (X × X) ≃L[𝕜] (X × X) :=
    { toFun := fun p ↦ (p.1, p.1 + p.2)
      invFun := fun q ↦ (q.1, q.2 - q.1)
      map_add' := fun p₁ p₂ ↦ by ext <;> simp; abel
      map_smul' := fun c p ↦ by ext <;> simp [smul_add]
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp
      continuous_toFun := continuous_fst.prodMk (continuous_fst.add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst) }
  let E : WithLp ∞ (X × X) ≃L[𝕜] WithLp ∞ (X × X) :=
    (WithLp.prodContinuousLinearEquiv ∞ 𝕜 X X).trans
      (E₀.trans (WithLp.prodContinuousLinearEquiv ∞ 𝕜 X X).symm)
  have hcomp_eq : (copairOp T K).comp (E : WithLp ∞ (X × X) →L[𝕜] WithLp ∞ (X × X)) =
      copairOp (T + K) K := by
    ext p
    change T p.fst + K (p.fst + p.snd) = (T p.fst + K p.fst) + K p.snd
    rw [map_add, add_assoc]
  have hcomp_coker : (copairOp (T + K) K).HasClosedFiniteCoker := by
    rw [← hcomp_eq]
    exact hTK.comp (hasClosedFiniteCoker_of_surjective E.surjective)
  rw [mem_phiCosingular_iff] at hK
  exact hK (T + K) hcomp_coker

/-- Inclusion between strictly cosingular operators, $\Phi$-cosingular operators, and the lower
semi-Fredholm perturbation class. -/
theorem proposition_4_2 [CompleteSpace X] [CompleteSpace Y] :
    {K : X →L[𝕜] Y | K.IsStrictlyCosingular} ⊆ phiCosingular 𝕜 X Y ∧
      phiCosingular 𝕜 X Y ⊆ pPhiNeg 𝕜 X Y :=
  ⟨isStrictlyCosingular_subset_phiCosingular, phiCosingular_subset_pPhiNeg⟩

/-- The class $\Phi\mathcal{C}(X, Y)$ is norm-closed in $\mathcal{L}(X, Y)$. -/
theorem proposition_4_3 [CompleteSpace X] [CompleteSpace Y] :
    IsClosed (phiCosingular 𝕜 X Y) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro T hT
  simp only [Set.mem_compl_iff, mem_phiCosingular_iff] at hT
  push Not at hT
  obtain ⟨S, hST, hS_not⟩ := hT
  obtain ⟨ε, hε, hball⟩ := ContinuousLinearMap.HasClosedFiniteCoker.exists_pos_norm_sub_lt hST
  refine ⟨ε, hε, fun T' hT' hT'_phi ↦ hS_not ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hT'
  have hnorm_lt : ‖copairOp S T' - copairOp S T‖ < ε :=
    (norm_copairOp_sub_copairOp_le S T' T).trans_lt hT'
  rw [mem_phiCosingular_iff] at hT'_phi
  exact hT'_phi S (hball (copairOp S T') hnorm_lt).1

/-- When $X$ is isomorphic to $X \times X$, the $\Phi$-cosingular operators coincide with the
lower semi-Fredholm perturbation class. -/
theorem theorem_4_4_part1 [CompleteSpace X] [CompleteSpace Y]
    (hiso : Nonempty (X ≃L[𝕜] X × X)) :
    phiCosingular 𝕜 X Y = pPhiNeg 𝕜 X Y := by
  refine subset_antisymm phiCosingular_subset_pPhiNeg fun K hK ↦ ?_
  rw [mem_phiCosingular_iff]
  intro S hSK
  obtain ⟨e⟩ := hiso
  let U : X ≃L[𝕜] WithLp ∞ (X × X) := e.trans (WithLp.prodContinuousLinearEquiv ∞ 𝕜 X X).symm
  let U₁ : X →L[𝕜] X := (fstLpL ∞ 𝕜 X X).comp U.toContinuousLinearMap
  let U₂ : X →L[𝕜] X := (sndLpL ∞ 𝕜 X X).comp U.toContinuousLinearMap
  have hcomp_eq : (copairOp S K).comp U.toContinuousLinearMap = S.comp U₁ + K.comp U₂ := by
    ext x
    simp [U₁, U₂]
  have hcomp_coker : (S.comp U₁ + K.comp U₂).HasClosedFiniteCoker := by
    rw [← hcomp_eq]
    exact hSK.comp (hasClosedFiniteCoker_of_surjective U.surjective)
  have h0 : (0 : X →L[𝕜] Y) ∈ pPhiPos 𝕜 X Y := fun T hT ↦ by simpa using hT
  have hKU₂ : K.comp (-U₂) ∈ pPhiNeg 𝕜 X Y :=
    (proposition_2_2 h0 hK (ContinuousLinearMap.id 𝕜 Y) (-U₂)).2.2.2
  rw [mem_pPhiNeg_iff] at hKU₂
  have hSU₁ : (S.comp U₁).HasClosedFiniteCoker := by
    simpa [ContinuousLinearMap.comp_neg, add_neg_cancel_right] using
      hKU₂ (S.comp U₁ + K.comp U₂) hcomp_coker
  have hfst_surj : Function.Surjective (fstLpL ∞ 𝕜 X X) := fun x ↦
    ⟨WithLp.toLp ∞ (x, (0 : X)), rfl⟩
  have hU₁_surj : Function.Surjective U₁ := hfst_surj.comp U.surjective
  exact hasClosedFiniteCoker_of_comp_surjective hU₁_surj hSU₁

private lemma exists_not_hasClosedFiniteCoker_copairOp_surjective
    (hquot : ∀ M : Submodule 𝕜 Y, IsClosed (M : Set Y) → ¬ M.CoFG →
      ∃ N : Submodule 𝕜 Y, M ≤ N ∧ IsClosed (N : Set Y) ∧ ¬ N.CoFG ∧
        ∃ K₀ : Submodule 𝕜 X, IsClosed (K₀ : Set X) ∧ Nonempty ((X ⧸ K₀) ≃L[𝕜] N))
    {K : X →L[𝕜] Y} (hK : ¬ K.IsStrictlyCosingular) :
    ∃ S : X →L[𝕜] Y, ¬ S.HasClosedFiniteCoker ∧ Function.Surjective (copairOp S K) := by
  rw [K.isStrictlyCosingular_iff_range_sup] at hK
  push Not at hK
  obtain ⟨M, hM_closed, hM_ncofg, hMK_top⟩ := hK
  obtain ⟨N, hMN, hN_closed, hN_ncofg, K₀, hK₀_closed, ⟨e⟩⟩ := hquot M hM_closed hM_ncofg
  have : IsClosed (K₀ : Set X) := hK₀_closed
  let S : X →L[𝕜] Y := N.subtypeL.comp ((e : (X ⧸ K₀) →L[𝕜] N).comp K₀.mkQL)
  have hS_range : S.range = N := by
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, rfl⟩
      exact (e (K₀.mkQL x)).2
    · obtain ⟨q, hq⟩ := e.surjective ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective K₀ q
      exact ⟨x, congrArg Subtype.val hq⟩
  have hS_not : ¬ S.HasClosedFiniteCoker := fun hS ↦
    hN_ncofg (hS_range ▸ hS.finite_coker)
  have hSK_surj : Function.Surjective (copairOp S K) := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.range_eq_top]
    rw [range_copairOp, hS_range, sup_comm]
    exact top_unique (hMK_top ▸ sup_le_sup_left hMN K.range)
  exact ⟨S, hS_not, hSK_surj⟩

/-- When every closed infinite-codimension subspace of $Y$ is contained in one isomorphic to a
quotient of $X$, the $\Phi$-cosingular operators coincide with the strictly cosingular operators. -/
theorem theorem_4_4_part2 [CompleteSpace X] [CompleteSpace Y]
    (hquot : ∀ M : Submodule 𝕜 Y, IsClosed (M : Set Y) → ¬ M.CoFG →
      ∃ N : Submodule 𝕜 Y, M ≤ N ∧ IsClosed (N : Set Y) ∧ ¬ N.CoFG ∧
        ∃ K₀ : Submodule 𝕜 X, IsClosed (K₀ : Set X) ∧ Nonempty ((X ⧸ K₀) ≃L[𝕜] N)) :
    phiCosingular 𝕜 X Y = {K : X →L[𝕜] Y | K.IsStrictlyCosingular} := by
  refine subset_antisymm (fun K hK ↦ ?_) isStrictlyCosingular_subset_phiCosingular
  by_contra hK_not
  obtain ⟨S, hS_not, hSK_surj⟩ :=
    exists_not_hasClosedFiniteCoker_copairOp_surjective hquot hK_not
  have hSK_coker : (copairOp S K).HasClosedFiniteCoker :=
    hasClosedFiniteCoker_of_surjective hSK_surj
  rw [mem_phiCosingular_iff] at hK
  exact hS_not (hK S hSK_coker)

/-- Equality criteria relating $\Phi\mathcal{C}(X, Y)$ to $P\Phi_-(X, Y)$ and to
$\mathcal{SC}(X, Y)$. -/
theorem theorem_4_4 [CompleteSpace X] [CompleteSpace Y] :
    (Nonempty (X ≃L[𝕜] X × X) → phiCosingular 𝕜 X Y = pPhiNeg 𝕜 X Y) ∧
    ((∀ M : Submodule 𝕜 Y, IsClosed (M : Set Y) → ¬ M.CoFG →
      ∃ N : Submodule 𝕜 Y, M ≤ N ∧ IsClosed (N : Set Y) ∧ ¬ N.CoFG ∧
        ∃ K₀ : Submodule 𝕜 X, IsClosed (K₀ : Set X) ∧
          Nonempty ((X ⧸ K₀) ≃L[𝕜] N)) →
      phiCosingular 𝕜 X Y = {K : X →L[𝕜] Y | K.IsStrictlyCosingular}) :=
  ⟨fun hiso ↦ theorem_4_4_part1 hiso, fun hquot ↦ theorem_4_4_part2 hquot⟩

/-- If $\Phi_-(X, Y) \neq \emptyset$ and $Y$ is superprojective, then
$\Phi\mathcal{C}(X, Y) = \mathcal{SC}(X, Y)$. -/
theorem corollary_4_5 [CompleteSpace X] [CompleteSpace Y]
    (hphi : (phiNegSet 𝕜 X Y).Nonempty) (hY : NormedSpace.IsSuperprojective 𝕜 Y) :
    phiCosingular 𝕜 X Y = {K : X →L[𝕜] Y | K.IsStrictlyCosingular} := by
  classical
  apply theorem_4_4_part2
  obtain ⟨T₀, hT₀⟩ := hphi
  rw [mem_phiNegSet_iff] at hT₀
  have hT₀_closed : IsClosed (T₀.range : Set Y) := hT₀.isClosed_range
  have hT₀_cofg : T₀.range.CoFG := hT₀.finite_coker
  intro M hM_closed hM_ncofg
  obtain ⟨N, hMN, hN_closed, hN_ncofg, hN_compl⟩ := hY M hM_closed hM_ncofg
  obtain ⟨C, hNC⟩ := hN_compl.exists_isTopCompl
  have hC_closed : IsClosed (C : Set Y) := hNC.isClosed'
  let N₀ : Submodule 𝕜 Y := N ⊓ T₀.range
  have hN₀_closed : IsClosed (N₀ : Set Y) := hN_closed.inter hT₀_closed
  have hN₀_cofg : (N₀.comap N.subtype).CoFG := by
    let φ : N →ₗ[𝕜] (Y ⧸ T₀.range) := T₀.range.mkQ.comp N.subtype
    have hker : LinearMap.ker φ = N₀.comap N.subtype := by
      ext ⟨y, hy⟩
      simp [φ, N₀]
    have : FiniteDimensional 𝕜 (Y ⧸ T₀.range) := hT₀_cofg
    have : FiniteDimensional 𝕜 (LinearMap.range φ) :=
      Submodule.finiteDimensional_of_le (le_top : LinearMap.range φ ≤ ⊤)
    exact hker ▸ Module.Finite.equiv φ.quotKerEquivRange.symm
  obtain ⟨F, hFN, _, hN₀F_disj, hN₀F_eq⟩ :=
    exists_finiteDimensional_isCompl_of_le (inf_le_left : N₀ ≤ N) hN₀_cofg
  let N' : Submodule 𝕜 Y := M ⊔ N₀
  have hMN' : M ≤ N' := le_sup_left
  have hN'N : N' ≤ N := sup_le hMN inf_le_left
  have hN'_ncofg : ¬ N'.CoFG := fun hN'_cofg ↦ hN_ncofg (hN'_cofg.of_le hN'N)
  let F₁ : Submodule 𝕜 Y := F ⊓ N'
  have hN'_eq : N' = N₀ ⊔ F₁ := by
    have hmod := sup_inf_assoc_of_le F (le_sup_right : N₀ ≤ N')
    rw [hN₀F_eq, inf_eq_right.mpr hN'N] at hmod
    exact hmod
  have hF₁_fin : FiniteDimensional 𝕜 F₁ := Submodule.finiteDimensional_of_le inf_le_left
  have hN'_closed : IsClosed (N' : Set Y) := by
    rw [hN'_eq]
    exact Submodule.isClosed_sup_finiteDimensional N₀ F₁ hN₀_closed
  let D : Submodule 𝕜 Y := F ⊔ C
  have hD_closed : IsClosed (D : Set Y) := by
    dsimp only [D]
    rw [sup_comm]
    exact Submodule.isClosed_sup_finiteDimensional C F hC_closed
  have hN₀D_compl : IsCompl N₀ D := by
    refine ⟨Submodule.disjoint_def.mpr fun y hyN₀ hyD ↦ ?_, codisjoint_iff.mpr ?_⟩
    · rw [Submodule.mem_sup] at hyD
      obtain ⟨f, hfF, c, hcC, rfl⟩ := hyD
      have hcN : c ∈ N := by
        have h1 : f + c ∈ N := hyN₀.1
        have h2 : f ∈ N := hFN hfF
        simpa using N.sub_mem h1 h2
      have hc0 : c = 0 := Submodule.disjoint_def.mp hNC.isCompl.disjoint c hcN hcC
      rw [hc0, add_zero] at hyN₀ ⊢
      exact Submodule.disjoint_def.mp hN₀F_disj f hyN₀ hfF
    · rw [← sup_assoc, hN₀F_eq]
      exact hNC.isCompl.sup_eq_top
  have hN₀D_top : N₀.IsTopCompl D :=
    Submodule.IsCompl.isTopCompl_of_isClosed hN₀D_compl hN₀_closed hD_closed
  let P₀ : Y →L[𝕜] N₀ := N₀.projectionOntoL D hN₀D_top
  have hP₀T₀_surj : Function.Surjective (P₀.comp T₀) := by
    rintro ⟨y, hyN, x, rfl⟩
    refine ⟨x, ?_⟩
    change P₀ ((⟨T₀ x, hyN, x, rfl⟩ : N₀) : Y) = ⟨T₀ x, hyN, x, rfl⟩
    exact N₀.projectionOntoL_apply_left hN₀D_top ⟨T₀ x, hyN, x, rfl⟩
  have hC_inf : ¬ FiniteDimensional 𝕜 C := fun _ ↦
    hN_ncofg (Module.Finite.equiv (N.quotientEquivOfIsTopCompl C hNC).symm.toLinearEquiv)
  have hCT₀_inf : ¬ FiniteDimensional 𝕜 (C ⊓ T₀.range : Submodule 𝕜 Y) := fun _ ↦ by
    let ψ : C →ₗ[𝕜] (Y ⧸ T₀.range) := T₀.range.mkQ.comp C.subtype
    have hker_eq : LinearMap.ker ψ = T₀.range.comap C.subtype := by
      ext ⟨y, hy⟩
      simp [ψ]
    let eKer : T₀.range.comap C.subtype ≃ₗ[𝕜] (C ⊓ T₀.range : Submodule 𝕜 Y) :=
      { toFun := fun x ↦ ⟨x.1, ⟨x.1.2, x.2⟩⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have : FiniteDimensional 𝕜 (LinearMap.ker ψ) :=
      hker_eq ▸ Module.Finite.equiv eKer.symm
    have : FiniteDimensional 𝕜 (Y ⧸ T₀.range) := hT₀_cofg
    have : FiniteDimensional 𝕜 (LinearMap.range ψ) :=
      Submodule.finiteDimensional_of_le (le_top : LinearMap.range ψ ≤ ⊤)
    have : Module.Finite 𝕜 (C ⧸ LinearMap.ker ψ) :=
      Module.Finite.equiv ψ.quotKerEquivRange.symm
    exact hC_inf (Module.Finite.of_submodule_quotient (LinearMap.ker ψ))
  have hDT₀_inf : ¬ FiniteDimensional 𝕜 (D ⊓ T₀.range : Submodule 𝕜 Y) := fun _ ↦
    hCT₀_inf (Submodule.finiteDimensional_of_le (inf_le_inf_right T₀.range (le_sup_right : C ≤ D)))
  have hker_inf : ¬ FiniteDimensional 𝕜 (P₀.comp T₀).ker := fun _ ↦ by
    let φ : (P₀.comp T₀).ker →ₗ[𝕜] (D ⊓ T₀.range : Submodule 𝕜 Y) :=
      { toFun := fun x ↦
          ⟨T₀ x.1, (N₀.ker_projectionOntoL hN₀D_top) ▸ x.2, ⟨x.1, rfl⟩⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add T₀ x₁.1 x₂.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul T₀ c x.1) }
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨y, hyD, x, rfl⟩
      have hx_ker : x ∈ (P₀.comp T₀).ker :=
        N₀.projectionOntoL_apply_eq_zero_of_mem_right hN₀D_top hyD
      exact ⟨⟨x, hx_ker⟩, rfl⟩
    exact hDT₀_inf (Module.Finite.of_surjective φ hφ_surj)
  let r : ℕ := Module.finrank 𝕜 F₁
  let b := Module.Basis.ofVectorSpace 𝕜 (P₀.comp T₀).ker
  have hinf_idx : Infinite (Module.Basis.ofVectorSpaceIndex 𝕜 (P₀.comp T₀).ker) :=
    ⟨fun _ ↦ hker_inf (Module.Finite.of_basis b)⟩
  let idxFn : Fin r → Module.Basis.ofVectorSpaceIndex 𝕜 (P₀.comp T₀).ker :=
    fun i ↦ Infinite.natEmbedding _ i
  have hidx_inj : Function.Injective idxFn :=
    (Infinite.natEmbedding _).injective.comp Fin.val_injective
  let v : Fin r → X := fun i ↦ (b (idxFn i) : X)
  have hv_li : LinearIndependent 𝕜 v :=
    (b.linearIndependent.comp idxFn hidx_inj).map' (P₀.comp T₀).ker.subtype
      (Submodule.ker_subtype _)
  let G₀ : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range v)
  have hG₀_le : G₀ ≤ (P₀.comp T₀).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (b (idxFn i)).2
  have hG₀_fin : FiniteDimensional 𝕜 G₀ := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  have hG₀_rank : Module.finrank 𝕜 G₀ = Module.finrank 𝕜 F₁ := by
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  let eGF : G₀ ≃L[𝕜] F₁ := (LinearEquiv.ofFinrankEq G₀ F₁ hG₀_rank).toContinuousLinearEquiv
  obtain ⟨X₁, hGX₁⟩ := (Submodule.ClosedComplemented.of_finiteDimensional G₀).exists_isTopCompl
  let P_G : X →L[𝕜] G₀ := G₀.projectionOntoL X₁ hGX₁
  let V : X →L[𝕜] Y :=
    N₀.subtypeL.comp (P₀.comp T₀) + F₁.subtypeL.comp ((eGF : G₀ →L[𝕜] F₁).comp P_G)
  have hV_range : V.range = N' := by
    rw [hN'_eq]
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, rfl⟩
      exact Submodule.add_mem _ (Submodule.mem_sup_left (P₀ (T₀ x)).2)
        (Submodule.mem_sup_right (eGF (P_G x)).2)
    · rw [Submodule.mem_sup] at hy
      obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := hy
      obtain ⟨x₀, hx₀⟩ := hP₀T₀_surj ⟨y₀, hy₀⟩
      change P₀ (T₀ x₀) = ⟨y₀, hy₀⟩ at hx₀
      let g₀ : X := G₀.projection X₁ hGX₁.isCompl x₀
      let x₁ : X := X₁.projection G₀ hGX₁.isCompl.symm x₀
      have hg₀_mem : g₀ ∈ G₀ := Submodule.projection_apply_mem _ x₀
      have hx₁_mem : x₁ ∈ X₁ := Submodule.projection_apply_mem _ x₀
      have hsum_x₀ : g₀ + x₁ = x₀ := Submodule.projection_add_projection_eq_self hGX₁.isCompl x₀
      have hP₀T₀_g₀ : P₀ (T₀ g₀) = 0 := hG₀_le hg₀_mem
      have hP₀T₀_x₁ : P₀ (T₀ x₁) = ⟨y₀, hy₀⟩ := by
        have hx₁_eq : x₁ = x₀ - g₀ := eq_sub_of_add_eq' hsum_x₀
        rw [hx₁_eq, map_sub, map_sub, hx₀, hP₀T₀_g₀, sub_zero]
      have hPG_x₁ : P_G x₁ = 0 := G₀.projectionOntoL_apply_eq_zero_of_mem_right hGX₁ hx₁_mem
      have hVx₁ : V x₁ = y₀ := by
        simp [V, hP₀T₀_x₁, hPG_x₁]
      let g₁ : G₀ := eGF.symm ⟨y₁, hy₁⟩
      have hP₀T₀_g₁ : P₀ (T₀ (g₁ : X)) = 0 := hG₀_le g₁.2
      have hPG_g₁ : P_G (g₁ : X) = g₁ := G₀.projectionOntoL_apply_left hGX₁ g₁
      have hVg₁ : V (g₁ : X) = y₁ := by
        simp [V, hP₀T₀_g₁, hPG_g₁, g₁]
      refine ⟨x₁ + (g₁ : X), ?_⟩
      rw [map_add]
      change V x₁ + V (g₁ : X) = y₀ + y₁
      rw [hVx₁, hVg₁]
  have : CompleteSpace N' := hN'_closed.completeSpace_coe
  let V' : X →L[𝕜] N' := V.codRestrict N' fun x ↦ hV_range ▸ V.mem_range_self x
  have hV'_surj : Function.Surjective V' := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ : y ∈ V.range := hV_range ▸ hy
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨N', hMN', hN'_closed, hN'_ncofg, V'.ker, V'.isClosed_ker,
    ⟨quotientKerEquivOfSurjective V' hV'_surj⟩⟩

/-- When $X$ surjects onto $X \times X$ and every closed infinite-codimension subspace of $Y$ is
contained in one isomorphic to a quotient of $X$, $P\Phi_-(X, Y) = \mathcal{SC}(X, Y)$. -/
theorem theorem_4_6 [CompleteSpace X] [CompleteSpace Y]
    (hXX : ∃ U : X →L[𝕜] (X × X), Function.Surjective U)
    (hquot : ∀ M : Submodule 𝕜 Y, IsClosed (M : Set Y) → ¬ M.CoFG →
      ∃ N : Submodule 𝕜 Y, M ≤ N ∧ IsClosed (N : Set Y) ∧ ¬ N.CoFG ∧
        ∃ K₀ : Submodule 𝕜 X, IsClosed (K₀ : Set X) ∧ Nonempty ((X ⧸ K₀) ≃L[𝕜] N)) :
    pPhiNeg 𝕜 X Y = {K : X →L[𝕜] Y | K.IsStrictlyCosingular} := by
  refine subset_antisymm (fun K hK ↦ ?_)
    (isStrictlyCosingular_subset_phiCosingular.trans phiCosingular_subset_pPhiNeg)
  by_contra hK_not
  obtain ⟨S₀, hS₀_not, hS₀K_surj⟩ :=
    exists_not_hasClosedFiniteCoker_copairOp_surjective hquot hK_not
  obtain ⟨U, hU_surj⟩ := hXX
  let U_inf : X →L[𝕜] WithLp ∞ (X × X) :=
    (WithLp.prodContinuousLinearEquiv ∞ 𝕜 X X).symm.toContinuousLinearMap.comp U
  have hU_inf_surj : Function.Surjective U_inf :=
    (WithLp.prodContinuousLinearEquiv ∞ 𝕜 X X).symm.surjective.comp hU_surj
  let V₁ : X →L[𝕜] X := (fstLpL ∞ 𝕜 X X).comp U_inf
  let V₂ : X →L[𝕜] X := (sndLpL ∞ 𝕜 X X).comp U_inf
  have hcomp_eq : (copairOp S₀ K).comp U_inf = S₀.comp V₁ + K.comp V₂ := by
    ext x
    simp [V₁, V₂]
  have hcomp_coker : (S₀.comp V₁ + K.comp V₂).HasClosedFiniteCoker := by
    rw [← hcomp_eq]
    exact hasClosedFiniteCoker_of_surjective (hS₀K_surj.comp hU_inf_surj)
  have hfst_surj : Function.Surjective (fstLpL ∞ 𝕜 X X) := fun x ↦
    ⟨WithLp.toLp ∞ (x, (0 : X)), rfl⟩
  have hV₁_surj : Function.Surjective V₁ := hfst_surj.comp hU_inf_surj
  have hS₀V₁_not : ¬ (S₀.comp V₁).HasClosedFiniteCoker := fun h ↦
    hS₀_not (hasClosedFiniteCoker_of_comp_surjective hV₁_surj h)
  have hKV₂_not : K.comp (-V₂) ∉ pPhiNeg 𝕜 X Y := fun hKV₂ ↦
    hS₀V₁_not <| by
      rw [mem_pPhiNeg_iff] at hKV₂
      simpa [ContinuousLinearMap.comp_neg, add_neg_cancel_right] using
        hKV₂ (S₀.comp V₁ + K.comp V₂) hcomp_coker
  have h0 : (0 : X →L[𝕜] Y) ∈ pPhiPos 𝕜 X Y := fun T hT ↦ by simpa using hT
  exact hKV₂_not (proposition_2_2 h0 hK (ContinuousLinearMap.id 𝕜 Y) (-V₂)).2.2.2

/-- Repaired version of the separability criterion: if $Y$ is separable, $X$ surjects onto
$X \times X$, and $\ell^1(\mathbb{N}, \mathbb{K})$ is isomorphic to a quotient of $X$, then
$P\Phi_-(X, Y) = \mathcal{SC}(X, Y)$. -/
theorem corollary_4_7_repaired [CompleteSpace X] [CompleteSpace Y]
    (hY : SeparableSpace Y)
    (hXX : ∃ U : X →L[𝕜] (X × X), Function.Surjective U)
    (hl1 : ∃ K₀ : Submodule 𝕜 X, IsClosed (K₀ : Set X) ∧
      Nonempty ((X ⧸ K₀) ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1)) :
    pPhiNeg 𝕜 X Y = {K : X →L[𝕜] Y | K.IsStrictlyCosingular} := by
  have : SeparableSpace Y := hY
  obtain ⟨K₀, hK₀_closed, ⟨e₀⟩⟩ := hl1
  have : IsClosed (K₀ : Set X) := hK₀_closed
  let qX : X →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    (e₀ : (X ⧸ K₀) →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1).comp K₀.mkQL
  have hqX_surj : Function.Surjective qX := e₀.surjective.comp (Submodule.mkQ_surjective K₀)
  have hquot : ∀ M : Submodule 𝕜 Y, IsClosed (M : Set Y) → ¬ M.CoFG →
      ∃ N : Submodule 𝕜 Y, M ≤ N ∧ IsClosed (N : Set Y) ∧ ¬ N.CoFG ∧
        ∃ K₁ : Submodule 𝕜 X, IsClosed (K₁ : Set X) ∧ Nonempty ((X ⧸ K₁) ≃L[𝕜] N) := by
    intro M hM_closed hM_ncofg
    have : CompleteSpace M := hM_closed.completeSpace_coe
    obtain ⟨qM, _, hqM_surj, _⟩ :=
      lp.exists_surjective_continuousLinearMap_of_separableSpace (𝕜 := 𝕜) (E := M)
    let p : X →L[𝕜] M := qM.comp qX
    have hp_surj : Function.Surjective p := hqM_surj.comp hqX_surj
    exact ⟨M, le_rfl, hM_closed, hM_ncofg, p.ker, p.isClosed_ker,
      ⟨quotientKerEquivOfSurjective p hp_surj⟩⟩
  exact theorem_4_6 hXX hquot

/-- Surjectivity property of $\Phi\mathcal{C}$: if $Q \colon Z \to X$ is surjective and
$K Q \in \Phi\mathcal{C}(Z, Y)$, then $K \in \Phi\mathcal{C}(X, Y)$. -/
theorem proposition_4_8 {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {K : X →L[𝕜] Y} {Q : Z →L[𝕜] X}
    (hQ : Function.Surjective Q) (hKQ : K.comp Q ∈ phiCosingular 𝕜 Z Y) :
    K ∈ phiCosingular 𝕜 X Y := by
  rw [mem_phiCosingular_iff]
  intro S hSK
  have hQQ_surj : Function.Surjective (Q.withLpProdMap ∞ Q) := by
    intro p
    obtain ⟨z₁, hz₁⟩ := hQ p.fst
    obtain ⟨z₂, hz₂⟩ := hQ p.snd
    refine ⟨WithLp.toLp ∞ (z₁, z₂), ?_⟩
    rw [ContinuousLinearMap.withLpProdMap_apply]
    dsimp
    rw [hz₁, hz₂]
    exact withLp_prod_ext rfl rfl
  have hcomp_coker : (copairOp (S.comp Q) (K.comp Q)).HasClosedFiniteCoker := by
    rw [← copairOp_comp_withLpProdMap S K Q]
    exact hSK.comp (hasClosedFiniteCoker_of_surjective hQQ_surj)
  rw [mem_phiCosingular_iff] at hKQ
  have hSQ_coker : (S.comp Q).HasClosedFiniteCoker := hKQ (S.comp Q) hcomp_coker
  exact hasClosedFiniteCoker_of_comp_surjective hQ hSQ_coker

/-- Dual characterization of $\Phi$-cosingularity: if $K' \in \Phi\mathcal{S}(Y', X')$, then
$K \in \Phi\mathcal{C}(X, Y)$. -/
theorem proposition_4_9_part1 [CompleteSpace X] [CompleteSpace Y]
    {K : X →L[𝕜] Y}
    (hK : (ContinuousLinearMap.precomp 𝕜 K : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) ∈
      phiSingular 𝕜 (StrongDual 𝕜 Y) (StrongDual 𝕜 X)) :
    K ∈ phiCosingular 𝕜 X Y := by
  rw [mem_phiCosingular_iff]
  intro S hSK
  have hSK_pre : (ContinuousLinearMap.precomp 𝕜 (copairOp S K) :
      StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 (WithLp ∞ (X × X))).IsUpperSemiFredholm :=
    (ContinuousLinearMap.isUpperSemiFredholm_precomp_iff (copairOp S K)).mpr hSK
  let e := dualWithLpInftyEquivWithLpOneDual 𝕜 X
  have he_upper : (e : StrongDual 𝕜 (WithLp ∞ (X × X)) →L[𝕜]
      WithLp 1 (StrongDual 𝕜 X × StrongDual 𝕜 X)).IsUpperSemiFredholm :=
    isUpperSemiFredholm_of_bijective e.bijective
  let S' : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X := ContinuousLinearMap.precomp 𝕜 S
  let K' : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X := ContinuousLinearMap.precomp 𝕜 K
  have hpair : (pairOp S' K').IsUpperSemiFredholm := by
    rw [← dualWithLpInftyEquivWithLpOneDual_comp_precomp_copairOp S K]
    exact he_upper.comp hSK_pre
  rw [mem_phiSingular_iff] at hK
  have hS_pre : S'.IsUpperSemiFredholm := hK S' hpair
  exact (ContinuousLinearMap.isUpperSemiFredholm_precomp_iff S).mp hS_pre

/-- Dual characterization of $\Phi$-singularity: if $K' \in \Phi\mathcal{C}(Y', X')$, then
$K \in \Phi\mathcal{S}(X, Y)$. -/
theorem proposition_4_9_part2 [CompleteSpace X] [CompleteSpace Y]
    {K : X →L[𝕜] Y}
    (hK : (ContinuousLinearMap.precomp 𝕜 K : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) ∈
      phiCosingular 𝕜 (StrongDual 𝕜 Y) (StrongDual 𝕜 X)) :
    K ∈ phiSingular 𝕜 X Y := by
  rw [mem_phiSingular_iff]
  intro S hSK
  have hSK_pre : (ContinuousLinearMap.precomp 𝕜 (pairOp S K) :
      StrongDual 𝕜 (WithLp 1 (Y × Y)) →L[𝕜] StrongDual 𝕜 X).HasClosedFiniteCoker :=
    (ContinuousLinearMap.hasClosedFiniteCoker_precomp_iff (pairOp S K)).mpr hSK
  let e := (dualWithLpOneEquivWithLpInftyDual 𝕜 Y).symm
  have he_coker : (e : WithLp ∞ (StrongDual 𝕜 Y × StrongDual 𝕜 Y) →L[𝕜]
      StrongDual 𝕜 (WithLp 1 (Y × Y))).HasClosedFiniteCoker :=
    hasClosedFiniteCoker_of_surjective e.surjective
  let S' : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X := ContinuousLinearMap.precomp 𝕜 S
  let K' : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X := ContinuousLinearMap.precomp 𝕜 K
  have hcopair : (copairOp S' K').HasClosedFiniteCoker := by
    rw [← precomp_pairOp_comp_dualWithLpOneEquivWithLpInftyDual_symm S K]
    exact hSK_pre.comp he_coker
  rw [mem_phiCosingular_iff] at hK
  have hS_pre : S'.HasClosedFiniteCoker := hK S' hcopair
  exact (ContinuousLinearMap.hasClosedFiniteCoker_precomp_iff S).mp hS_pre

/-- Transpose duality between $\Phi$-singular and $\Phi$-cosingular operators. -/
theorem proposition_4_9 [CompleteSpace X] [CompleteSpace Y] (K : X →L[𝕜] Y) :
    ((ContinuousLinearMap.precomp 𝕜 K : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) ∈
      phiSingular 𝕜 (StrongDual 𝕜 Y) (StrongDual 𝕜 X) →
      K ∈ phiCosingular 𝕜 X Y) ∧
    ((ContinuousLinearMap.precomp 𝕜 K : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) ∈
      phiCosingular 𝕜 (StrongDual 𝕜 Y) (StrongDual 𝕜 X) →
      K ∈ phiSingular 𝕜 X Y) :=
  ⟨fun hK ↦ proposition_4_9_part1 hK, fun hK ↦ proposition_4_9_part2 hK⟩

end PhiCosingularTheory

section FixedSpaceWitnesses

/-- Counterexample on $X = Y = \ell^1(\mathbb{N}, \mathbb{R})$ to the literal statement
$\mathcal{SC}(X, Y) = \Phi_-(X, Y)$: separability, surjections $X \to X \times X$ and
$X \times X \to X$, and quotient isomorphism to $\ell^1(\mathbb{N}, \mathbb{R})$ hold, while
$\mathrm{id}_{\ell^1} \in \Phi_-(\ell^1, \ell^1) \setminus \mathcal{SC}(\ell^1, \ell^1)$. -/
theorem corollary_4_7_counterexample :
    SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) ∧
    (∃ U : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 × lp (fun _ : ℕ ↦ ℝ) 1,
      Function.Surjective U) ∧
    (∃ V : (lp (fun _ : ℕ ↦ ℝ) 1 × lp (fun _ : ℕ ↦ ℝ) 1) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1,
      Function.Surjective V) ∧
    (∃ K₀ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
      IsClosed (K₀ : Set (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
      Nonempty ((lp (fun _ : ℕ ↦ ℝ) 1 ⧸ K₀) ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)) ∧
    {K : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 | K.IsStrictlyCosingular} ≠
      phiNegSet ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 1) := by
  have hsep : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.separableSpace (by simp : (1 : ℝ≥0∞) ≠ ⊤)
  let e := lpEquivProdLp ℝ 1 (by simp : (1 : ℝ≥0∞) ≠ ⊤)
  have hU : ∃ U : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 × lp (fun _ : ℕ ↦ ℝ) 1,
      Function.Surjective U := ⟨e.toContinuousLinearMap, e.surjective⟩
  have hV : ∃ V : (lp (fun _ : ℕ ↦ ℝ) 1 × lp (fun _ : ℕ ↦ ℝ) 1) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1,
      Function.Surjective V := ⟨e.symm.toContinuousLinearMap, e.symm.surjective⟩
  have hbot_closed : IsClosed ((⊥ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
      Set (lp (fun _ : ℕ ↦ ℝ) 1)) := isClosed_singleton
  have eBot : (lp (fun _ : ℕ ↦ ℝ) 1 ⧸ (⊥ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1))) ≃L[ℝ]
      lp (fun _ : ℕ ↦ ℝ) 1 := by
    let e0 := (Submodule.quotEquivOfEqBot (⊥ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) rfl).symm
    exact (e0.toContinuousLinearEquivOfContinuous
      ((⊥ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1)).mkQL).continuous).symm
  have hquot : ∃ K₀ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
      IsClosed (K₀ : Set (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
      Nonempty ((lp (fun _ : ℕ ↦ ℝ) 1 ⧸ K₀) ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1) :=
    ⟨⊥, hbot_closed, ⟨eBot⟩⟩
  have hid_phi : ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ∈
      phiNegSet ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 1) :=
    hasClosedFiniteCoker_of_surjective Function.surjective_id
  have hid_not_sc : ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ∉
      {K : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 | K.IsStrictlyCosingular} :=
    ContinuousLinearMap.not_isStrictlyCosingular_id_lp_one ℝ
  have hne : {K : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 | K.IsStrictlyCosingular} ≠
      phiNegSet ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 1) := by
    intro heq
    rw [heq] at hid_not_sc
    exact hid_not_sc hid_phi
  exact ⟨hsep, hU, hV, hquot, hne⟩

/-- Joint non-vacuity witness on the Hilbert sequence space $\ell^2(\mathbb{N}, \mathbb{R})$
inhabiting the hypotheses and class equalities of the main theorems. -/
theorem nonvacuity_phiCosingular_lp_two :
    (phiNegSet ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).Nonempty ∧
    NormedSpace.IsSuperprojective ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    Nonempty (lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) ∧
    phiCosingular ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) =
      {K : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 | K.IsStrictlyCosingular} ∧
    phiCosingular ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) =
      pPhiNeg ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∈
      phiCosingular ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∉
      phiCosingular ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have hphi : (phiNegSet ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).Nonempty :=
    ⟨ContinuousLinearMap.id ℝ _, hasClosedFiniteCoker_of_surjective Function.surjective_id⟩
  have hsuper : NormedSpace.IsSuperprojective ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    NormedSpace.isSuperprojective_lp_two ℝ
  have hiso : Nonempty (lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ]
      lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨lpEquivProdLp ℝ 2 (by simp : (2 : ℝ≥0∞) ≠ ⊤)⟩
  have heq_sc := corollary_4_5 hphi hsuper
  have heq_pphi := theorem_4_4_part1 (Y := lp (fun _ : ℕ ↦ ℝ) 2) hiso
  have h0_mem : (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∈
      phiCosingular ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) :=
    isStrictlyCosingular_subset_phiCosingular ContinuousLinearMap.isStrictlyCosingular_zero
  have hid_not : ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∉
      phiCosingular ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) := by
    intro hid
    have hcopair : (copairOp (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
        (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2))).HasClosedFiniteCoker := by
      apply ContinuousLinearMap.HasClosedFiniteCoker.of_cofg_range
      rw [range_copairOp]
      have hid_top : (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).range = ⊤ :=
        LinearMap.range_eq_top.mpr Function.surjective_id
      rw [hid_top, sup_top_eq]
      exact Submodule.CoFG.top
    rw [mem_phiCosingular_iff] at hid
    have h0_coker : (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ]
        lp (fun _ : ℕ ↦ ℝ) 2).HasClosedFiniteCoker := hid 0 hcopair
    have hbot_cofg : (⊥ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).CoFG := by
      have h0_range : (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).range = ⊥ :=
        LinearMap.range_zero
      exact h0_range ▸ h0_coker.finite_coker
    have : Module.Finite ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      Module.Finite.equiv (Submodule.quotEquivOfEqBot ⊥ rfl)
    exact Infinite.not_finite
      (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℝ)).finite
  exact ⟨hphi, hsuper, hiso, heq_sc, heq_pphi, h0_mem, hid_not⟩

end FixedSpaceWitnesses

end

end Papers.arxiv_2302_04506
