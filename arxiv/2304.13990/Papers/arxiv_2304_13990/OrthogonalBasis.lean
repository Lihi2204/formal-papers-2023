module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Gholami, Yousef Zamani,
   "Cartesian symmetry classes associated with certain subgroups of S_m", arXiv:2304.13990,
   https://arxiv.org/abs/2304.13990. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2304_13990.Decomposition

import PaperLib.GroupTheory.Perm.HomogeneousTransitivity
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace

/-!
# Dimensions of Cyclic Subspaces and Non-Existence of O-Bases

Develops Section 2 of Gholami and Zamani (`arXiv:2304.13990`):

- Exact dimension formulas for the cyclic subspaces $V_{ij}^\chi$ (`finrank_cyclicSubspace`,
  `finrank_cyclicSubspace_nat`) and for the Cartesian symmetry class $V^\chi(G)$
  (`finrank_cartesianSymmetryClass`, `finrank_cartesianSymmetryClass_of_ne_zero`).
- The norm-interval obstruction (`no_oBasis_of_norm_mem_Ioo`): if $\chi$ is a non-linear
  irreducible character and $\frac{\sqrt{2}}{2} < \|f_{ij}^\chi\| < 1$ for some $i, j$, then
  $V^\chi(G)$ admits no $O$-basis.
- Application to $2$-transitive permutation groups
  (`no_oBasis_stdPermChar_of_isMultiplyPretransitive`,
  `no_ambientHasOBasis_of_isMultiplyPretransitive`), and specialization to $S_m$ ($m \ge 3$) and
  $A_m$ ($m \ge 4$).

## Main declarations

- `finrank_cyclicSubspace` and `finrank_cyclicSubspace_nat`: dimension formula
  $\dim V_{ij}^\chi = \chi(1)[\chi, 1_{G_j}]$.
- `finrank_cartesianSymmetryClass` and `finrank_cartesianSymmetryClass_of_ne_zero`: dimension
  formula
  $\dim V^\chi(G) = (\dim V)\chi(1)\sum_{q \in G \backslash \alpha} [\chi, 1_{G_{q.\mathrm{out}}}]$.
- `no_oBasis_of_norm_mem_Ioo`: non-existence of an $O$-basis when $\chi(1) \ne 1$ and
  $\frac{\sqrt{2}}{2} < \|f_{ij}^\chi\| < 1$.
- `stdPermChar` and `isIrreducibleCharacter_stdPermChar`: the standard character $\theta - 1$ of a
  $2$-transitive permutation group and its irreducibility for $|\alpha| \ge 3$.
- `no_oBasis_stdPermChar_of_isMultiplyPretransitive`, `no_oBasis_stdPermChar_top`,
  `no_oBasis_stdPermChar_alternatingGroup`, `no_ambientHasOBasis_of_isMultiplyPretransitive`,
  `no_ambientHasOBasis_top`, and `no_ambientHasOBasis_alternatingGroup`: non-existence of $O$-bases
  for $2$-transitive groups, $S_m$ ($m \ge 3$), and $A_m$ ($m \ge 4$).

## Source correspondence

- Section 2 (`Cartesian_Symmetry_Classes_1402_09_10.tex`, lines 221–326): Theorem 2.1, Corollary
  2.2, Theorem 2.3, Corollary 2.4, and Corollary 2.5.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_13990

open scoped InnerProductSpace BigOperators

noncomputable section

/-! ### Dimensions of Cyclic Subspaces and Cartesian Symmetry Classes -/

section CyclicDimension

variable {ι α : Type*} [Fintype ι] [Fintype α]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private lemma trace_eq_finrank_range_of_idem {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (P : E →ₗ[ℂ] E) (hidem : ∀ x : E, P (P x) = P x) :
    LinearMap.trace ℂ E P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have hproj : LinearMap.IsProj (LinearMap.range P) P :=
    ⟨fun x ↦ LinearMap.mem_range_self P x, by
      rintro _ ⟨x, rfl⟩
      exact hidem x⟩
  conv_lhs =>
    rw [hproj.eq_conj_prodMap, LinearMap.trace_conj', LinearMap.trace_prodMap',
      LinearMap.trace_id, map_zero, add_zero]

/-- **Theorem 2.1**: the dimension of the cyclic subspace $V_{ij}^\chi$ equals
$\chi(1)[\chi, 1_{G_j}]$. -/
theorem finrank_cyclicSubspace [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (f : OrthonormalBasis ι ℂ V)
    [FiniteDimensional ℂ V] (i : ι) (j : α) :
    (Module.finrank ℂ (cyclicSubspace G χ f i j) : ℂ) =
      χ 1 * charInner (MulAction.stabilizer G j)
        (fun g : MulAction.stabilizer G j ↦ χ g.1) 1 := by
  classical
  let Vij : Submodule ℂ (CartesianSpace α V) :=
    Submodule.span ℂ (Set.range fun y : MulAction.orbit G j ↦ stdBasisVec f i y.1)
  have hv_inner : ∀ y₁ y₂ : MulAction.orbit G j,
      ⟪stdBasisVec f i y₁.1, stdBasisVec f i y₂.1⟫_ℂ = if y₁ = y₂ then 1 else 0 := by
    intro y₁ y₂
    rw [inner_stdBasisVec]
    by_cases h : y₁ = y₂
    · subst h
      simp
    · have hval : y₁.1 ≠ y₂.1 := fun hv ↦ h (Subtype.ext hv)
      simp [h, hval]
  have hv_li : LinearIndependent ℂ (fun y : MulAction.orbit G j ↦ stdBasisVec f i y.1) := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun y hy ↦ ?_) (fun y₁ y₂ hne ↦ ?_)
    · have h1 := hv_inner y y
      rw [hy, inner_zero_left] at h1
      simp at h1
    · dsimp only
      rw [hv_inner, ite_eq_right (fun h ↦ hne h)]
  let bVij : Module.Basis (MulAction.orbit G j) ℂ Vij :=
    (Module.Basis.span hv_li).map (LinearEquiv.ofEq _ _ rfl)
  have hbVij_apply : ∀ y : MulAction.orbit G j,
      (bVij y : CartesianSpace α V) = stdBasisVec f i y.1 := fun y ↦ by
    simp [bVij, Module.Basis.span_apply]
  have hVij_inv : ∀ u ∈ Vij, cartesianSymmetrizer G χ u ∈ Vij := by
    have hle : Vij ≤ Vij.comap (cartesianSymmetrizer G χ) := by
      rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      change cartesianSymmetrizer G χ (stdBasisVec f i y.1) ∈ Vij
      rw [cartesianSymmetrizer_apply]
      refine Submodule.smul_mem Vij _ (Submodule.sum_mem Vij fun τ _ ↦ ?_)
      refine Submodule.smul_mem Vij _ ?_
      rw [cartesianPermOp_stdBasisVec]
      rcases y.2 with ⟨σ, hσ⟩
      have horb : τ.1 y.1 ∈ MulAction.orbit G j := ⟨τ * σ, by
        change (τ.1 * σ.1) j = τ.1 y.1
        rw [Equiv.Perm.mul_apply]
        exact congrArg τ.1 hσ⟩
      exact Submodule.subset_span ⟨⟨τ.1 y.1, horb⟩, rfl⟩
    exact fun u hu ↦ hle hu
  let P : Vij →ₗ[ℂ] Vij := (cartesianSymmetrizer G χ).restrict hVij_inv
  have hrange_map : (LinearMap.range P).map Vij.subtype = cyclicSubspace G χ f i j := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      have hle : Vij ≤ (cyclicSubspace G χ f i j).comap (cartesianSymmetrizer G χ) := by
        rw [Submodule.span_le]
        rintro _ ⟨y, rfl⟩
        rcases y.2 with ⟨σ, hσ⟩
        change cartesianSymmetrizer G χ (stdBasisVec f i y.1) ∈ cyclicSubspace G χ f i j
        rw [← hσ]
        exact symmBasisVec_smul_mem_cyclicSubspace G χ f i j σ
      exact hle u.2
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨σ, rfl⟩
      have hmem : stdBasisVec f i (σ.1 j) ∈ Vij :=
        Submodule.subset_span ⟨⟨σ.1 j, ⟨σ, rfl⟩⟩, rfl⟩
      exact ⟨P ⟨stdBasisVec f i (σ.1 j), hmem⟩, ⟨⟨stdBasisVec f i (σ.1 j), hmem⟩, rfl⟩, rfl⟩
  have hfin_eq :
      Module.finrank ℂ (cyclicSubspace G χ f i j) = Module.finrank ℂ (LinearMap.range P) := by
    rw [← hrange_map]
    exact (Submodule.equivMapOfInjective Vij.subtype (Submodule.subtype_injective Vij)
      (LinearMap.range P)).symm.finrank_eq
  have hidem : ∀ x : Vij, P (P x) = P x := fun x ↦
    Subtype.ext (cartesianSymmetrizer_idem G hχ x.1)
  rw [hfin_eq, ← trace_eq_finrank_range_of_idem P hidem,
    LinearMap.trace_eq_matrix_trace (b := bVij), Matrix.trace]
  have hdiag : ∀ y : MulAction.orbit G j,
      Matrix.diag (LinearMap.toMatrix bVij bVij P) y =
        (‖symmBasisVec G χ f i j‖ ^ 2 : ℂ) := by
    intro y
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hrepr : P (bVij y) = ∑ z : MulAction.orbit G j, (bVij.repr (P (bVij y))) z • bVij z :=
      (bVij.sum_repr (P (bVij y))).symm
    have hval := congrArg (fun w : Vij ↦ ⟪stdBasisVec f i y.1, (w : CartesianSpace α V)⟫_ℂ) hrepr
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, inner_sum, inner_smul_right,
      hbVij_apply, hv_inner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hval
    rw [← hval]
    have hPy : (P (bVij y) : CartesianSpace α V) = symmBasisVec G χ f i y.1 := by
      simp only [P, LinearMap.restrict_apply, hbVij_apply]
      rfl
    rw [hPy]
    have hconj : ⟪stdBasisVec f i y.1, symmBasisVec G χ f i y.1⟫_ℂ =
        ⟪symmBasisVec G χ f i y.1, symmBasisVec G χ f i y.1⟫_ℂ := by
      calc ⟪stdBasisVec f i y.1, symmBasisVec G χ f i y.1⟫_ℂ
          = star ⟪symmBasisVec G χ f i y.1, stdBasisVec f i y.1⟫_ℂ :=
              (inner_conj_symm _ _).symm
        _ = star ⟪symmBasisVec G χ f i y.1, symmBasisVec G χ f i y.1⟫_ℂ := by
              rw [inner_symmBasisVec_stdBasisVec G hχ]
        _ = ⟪symmBasisVec G χ f i y.1, symmBasisVec G χ f i y.1⟫_ℂ :=
              inner_self_conj _
    rw [hconj, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    rcases y.2 with ⟨σ, hσ⟩
    change σ.1 j = y.1 at hσ
    have hnorm_y : ‖symmBasisVec G χ f i y.1‖ = ‖symmBasisVec G χ f i j‖ := by
      rw [← hσ, ← cartesianPermOp_symmBasisVec G hχ σ f i j, LinearIsometryEquiv.norm_map]
    simp [hnorm_y]
  simp_rw [hdiag]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_sq_symmBasisVec G hχ f i j]
  have horb_card : Fintype.card (MulAction.orbit G j) = (MulAction.stabilizer G j).index := by
    rw [Fintype.card_congr (MulAction.orbitEquivQuotientStabilizer G j),
      ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  have hidx_ne : ((MulAction.stabilizer G j).index : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  rw [horb_card, mul_div_cancel₀ _ hidx_ne]

/-- Natural-number form of **Theorem 2.1**:
$\dim V_{ij}^\chi = \lfloor \mathrm{Re}(\chi(1)[\chi, 1_{G_j}]) \rfloor$. -/
theorem finrank_cyclicSubspace_nat [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (f : OrthonormalBasis ι ℂ V)
    [FiniteDimensional ℂ V] (i : ι) (j : α) :
    Module.finrank ℂ (cyclicSubspace G χ f i j) =
      Nat.floor (χ 1 * charInner (MulAction.stabilizer G j)
        (fun g : MulAction.stabilizer G j ↦ χ g.1) 1).re := by
  have h := congrArg Complex.re (finrank_cyclicSubspace G hχ f i j)
  simp only [Complex.natCast_re] at h
  rw [← h, Nat.floor_natCast]

/-- **Corollary 2.2**: dimension of the Cartesian symmetry class $V^\chi(G)$ summed over all
$G$-orbits in $\alpha$:
$\dim V^\chi(G) = (\dim V)\chi(1)\sum_{q \in G \backslash \alpha} [\chi, 1_{G_{q.\mathrm{out}}}]$.
-/
theorem finrank_cartesianSymmetryClass [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) [Fintype G] {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V]
    [Fintype (MulAction.orbitRel.Quotient G α)] :
    (Module.finrank ℂ (cartesianSymmetryClass (V := V) G χ) : ℂ) =
      (Module.finrank ℂ V : ℂ) * χ 1 *
        ∑ q : MulAction.orbitRel.Quotient G α,
          charInner (MulAction.stabilizer G q.out)
            (fun g : MulAction.stabilizer G q.out ↦ χ g.1) 1 := by
  rw [finrank_cartesianSymmetryClass_eq_sum_cyclicSubspace G hχ f, Nat.cast_sum,
    Fintype.sum_prod_type]
  simp_rw [finrank_cyclicSubspace G hχ f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Module.finrank_eq_card_basis f.toBasis, ← Finset.mul_sum]
  ring

/-- **Corollary 2.2** (restricted to orbits with $[\chi, 1_{G_{q.\mathrm{out}}}] \ne 0$). -/
theorem finrank_cartesianSymmetryClass_of_ne_zero [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) [Fintype G] {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V]
    [Fintype (MulAction.orbitRel.Quotient G α)] :
    (Module.finrank ℂ (cartesianSymmetryClass (V := V) G χ) : ℂ) =
      (Module.finrank ℂ V : ℂ) * χ 1 *
        ∑ q : {q : MulAction.orbitRel.Quotient G α //
          charInner (MulAction.stabilizer G q.out)
            (fun g : MulAction.stabilizer G q.out ↦ χ g.1) 1 ≠ 0},
          charInner (MulAction.stabilizer G q.1.out)
            (fun g : MulAction.stabilizer G q.1.out ↦ χ g.1) 1 := by
  let p : MulAction.orbitRel.Quotient G α → Prop := fun q ↦
    charInner (MulAction.stabilizer G q.out)
      (fun g : MulAction.stabilizer G q.out ↦ χ g.1) 1 ≠ 0
  let g : MulAction.orbitRel.Quotient G α → ℂ := fun q ↦
    charInner (MulAction.stabilizer G q.out)
      (fun g : MulAction.stabilizer G q.out ↦ χ g.1) 1
  rw [finrank_cartesianSymmetryClass G hχ f]
  congr 1
  symm
  calc ∑ q : {q : MulAction.orbitRel.Quotient G α // p q}, g q.1
      = ∑ q ∈ Finset.univ.filter p, g q :=
        (Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp [p]) g).symm
    _ = ∑ q : MulAction.orbitRel.Quotient G α, g q := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hq : p q
        · exact ite_eq_left hq
        · have hg0 : g q = 0 := by
            simp only [p, not_ne_iff] at hq
            exact hq
          rw [ite_eq_right hq, hg0]

end CyclicDimension

/-! ### Non-Existence of O-Bases from the Norm Interval $(\sqrt{2}/2, 1)$ -/

section NormObstruction

variable {ι α : Type*} [Fintype ι] [Fintype α]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **Theorem 2.3**: if $\chi$ is a non-linear irreducible character ($\chi(1) \ne 1$) and there
exist $i_0, j_0$ such that $\frac{\sqrt{2}}{2} < \|f_{i_0 j_0}^\chi\| < 1$, then $V^\chi(G)$ has
no $O$-basis. -/
theorem no_oBasis_of_norm_mem_Ioo [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (hnonlin : χ 1 ≠ 1)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V]
    (i₀ : ι) (j₀ : α)
    (hlo : Real.sqrt 2 / 2 < ‖symmBasisVec G χ f i₀ j₀‖)
    (hhi : ‖symmBasisVec G χ f i₀ j₀‖ < 1) :
    ¬ HasOBasis G χ f := by
  classical
  rintro ⟨S, hS_li, hS_span, hS_orth⟩
  obtain ⟨d, _, hd_eq⟩ := hχ.exists_nat_degree
  have hd_gt_one : 1 < d := by
    by_contra hle
    have hd1 : d = 1 := by omega
    apply hnonlin
    simp [hd_eq, hd1]
  set a : ℝ := ‖symmBasisVec G χ f i₀ j₀‖ ^ 2
  have ha_def : ‖symmBasisVec G χ f i₀ j₀‖ ^ 2 = a := rfl
  have ha_half : (1 : ℝ) / 2 < a := by
    have hsq : (Real.sqrt 2 / 2) ^ 2 < a := by
      rw [← ha_def]
      nlinarith [Real.sqrt_nonneg 2, norm_nonneg (symmBasisVec G χ f i₀ j₀)]
    have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  have ha_lt_one : a < 1 := by
    rw [← ha_def]
    nlinarith [norm_nonneg (symmBasisVec G χ f i₀ j₀)]
  have ha_pos : 0 < a := by linarith
  have ha_orbit : ∀ y ∈ MulAction.orbit G j₀, ‖symmBasisVec G χ f i₀ y‖ ^ 2 = a := by
    rintro y ⟨σ, rfl⟩
    change ‖symmBasisVec G χ f i₀ (σ.1 j₀)‖ ^ 2 = a
    rw [← cartesianPermOp_symmBasisVec G hχ σ f i₀ j₀, LinearIsometryEquiv.norm_map, ha_def]
  let S₀ : Finset α := Finset.univ.filter fun y : α ↦ y ∈ MulAction.orbit G j₀ ∧ (i₀, y) ∈ S
  let ι₀ : S₀ → S := fun s ↦ ⟨(i₀, s.1), (Finset.mem_filter.mp s.2).2.2⟩
  have hι₀_inj : Function.Injective ι₀ := fun s₁ s₂ h ↦
    Subtype.ext (congrArg (fun p : S ↦ p.1.2) h)
  have hS₀_li : LinearIndependent ℂ (fun s : S₀ ↦ symmBasisVec G χ f i₀ s.1) :=
    hS_li.comp ι₀ hι₀_inj
  have hS₀_le :
      Submodule.span ℂ (Set.range fun s : S₀ ↦ symmBasisVec G χ f i₀ s.1) ≤
        cyclicSubspace G χ f i₀ j₀ := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    rcases (Finset.mem_filter.mp s.2).2.1 with ⟨σ, hσ⟩
    change symmBasisVec G χ f i₀ s.1 ∈ cyclicSubspace G χ f i₀ j₀
    rw [← hσ]
    exact symmBasisVec_smul_mem_cyclicSubspace G χ f i₀ j₀ σ
  have hS₀_span :
      Submodule.span ℂ (Set.range fun s : S₀ ↦ symmBasisVec G χ f i₀ s.1) =
        cyclicSubspace G χ f i₀ j₀ := by
    refine le_antisymm hS₀_le ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, rfl⟩
    let bS : Module.Basis S ℂ (cartesianSymmetryClass (V := V) G χ) :=
      (Module.Basis.span hS_li).map (LinearEquiv.ofEq _ _ hS_span)
    have hbS_apply : ∀ p : S,
        (bS p : CartesianSpace α V) = symmBasisVec G χ f p.1.1 p.1.2 := fun p ↦ by
      simp [bS, Module.Basis.span_apply]
    let v : cartesianSymmetryClass (V := V) G χ :=
      ⟨symmBasisVec G χ f i₀ (σ.1 j₀), symmBasisVec_mem G χ f i₀ (σ.1 j₀)⟩
    have hv_eq : (v : CartesianSpace α V) =
        ∑ p : S, (bS.repr v) p • symmBasisVec G χ f p.1.1 p.1.2 := by
      have hsum := congrArg Subtype.val (bS.sum_repr v).symm
      simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbS_apply] using hsum
    have hcoeff_zero : ∀ p : S, p ∉ Finset.univ.image ι₀ → (bS.repr v) p = 0 := by
      intro p hp_not
      have horth_p : ⟪symmBasisVec G χ f p.1.1 p.1.2, (v : CartesianSpace α V)⟫_ℂ = 0 := by
        by_cases hi : p.1.1 = i₀
        · have horb_p : p.1.2 ∉ MulAction.orbit G j₀ := by
            intro horb
            have hs_mem : p.1.2 ∈ S₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, horb, hi ▸ p.2⟩
            refine hp_not (Finset.mem_image.mpr ⟨⟨p.1.2, hs_mem⟩, Finset.mem_univ _, ?_⟩)
            ext
            · exact hi.symm
            · rfl
          refine inner_symmBasisVec_of_not_same_orbit G hχ f p.1.1 i₀ fun τ hτ ↦ horb_p ?_
          refine ⟨τ⁻¹ * σ, ?_⟩
          change (τ⁻¹.1 * σ.1) j₀ = p.1.2
          rw [Equiv.Perm.mul_apply, ← hτ, Subgroup.coe_inv]
          exact Equiv.symm_apply_apply τ.1 p.1.2
        · exact inner_symmBasisVec_of_ne_left G hχ f hi p.1.2 (σ.1 j₀)
      have hinner_p := congrArg (fun w ↦ ⟪symmBasisVec G χ f p.1.1 p.1.2, w⟫_ℂ) hv_eq
      simp only [horth_p, inner_sum, inner_smul_right] at hinner_p
      have hsingle :
          ∑ q : S, (bS.repr v) q *
            ⟪symmBasisVec G χ f p.1.1 p.1.2, symmBasisVec G χ f q.1.1 q.1.2⟫_ℂ =
          (bS.repr v) p *
            ⟪symmBasisVec G χ f p.1.1 p.1.2, symmBasisVec G χ f p.1.1 p.1.2⟫_ℂ := by
        refine Finset.sum_eq_single p (fun q _ hqp ↦ ?_)
          (fun hp_univ ↦ (hp_univ (Finset.mem_univ p)).elim)
        rw [hS_orth hqp.symm, mul_zero]
      rw [hsingle] at hinner_p
      have hne_self :
          ⟪symmBasisVec G χ f p.1.1 p.1.2, symmBasisVec G χ f p.1.1 p.1.2⟫_ℂ ≠ 0 := by
        rw [inner_self_ne_zero]
        exact hS_li.ne_zero p
      exact (mul_eq_zero.mp hinner_p.symm).resolve_right hne_self
    have hv_restrict :
        (v : CartesianSpace α V) =
          ∑ s : S₀, (bS.repr v) (ι₀ s) • symmBasisVec G χ f i₀ s.1 := by
      rw [hv_eq, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι₀))
        (fun p _ hp_not ↦ by rw [hcoeff_zero p hp_not, zero_smul]),
        Finset.sum_image (fun s₁ _ s₂ _ h ↦ hι₀_inj h)]
    change (v : CartesianSpace α V) ∈ _
    rw [hv_restrict]
    exact Submodule.sum_mem _ fun s _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  let bS₀ : Module.Basis S₀ ℂ (cyclicSubspace G χ f i₀ j₀) :=
    (Module.Basis.span hS₀_li).map (LinearEquiv.ofEq _ _ hS₀_span)
  have hfin_S₀ : Module.finrank ℂ (cyclicSubspace G χ f i₀ j₀) = S₀.card := by
    rw [Module.finrank_eq_card_basis bS₀, Fintype.card_coe]
  have hfin_formula :
      (Module.finrank ℂ (cyclicSubspace G χ f i₀ j₀) : ℂ) =
        (Fintype.card (MulAction.orbit G j₀) : ℂ) * (a : ℂ) := by
    have horb_card : Fintype.card (MulAction.orbit G j₀) = (MulAction.stabilizer G j₀).index := by
      rw [Fintype.card_congr (MulAction.orbitEquivQuotientStabilizer G j₀),
        ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    have hidx_ne : ((MulAction.stabilizer G j₀).index : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
    rw [finrank_cyclicSubspace G hχ f i₀ j₀,
      ← div_mul_cancel₀ (χ 1 * charInner (MulAction.stabilizer G j₀)
        (fun g : MulAction.stabilizer G j₀ ↦ χ g.1) 1) hidx_ne,
      ← norm_sq_symmBasisVec G hχ f i₀ j₀, horb_card, mul_comm]
    push_cast [a]
    rfl
  have hS₀_real : (S₀.card : ℝ) = (Fintype.card (MulAction.orbit G j₀) : ℝ) * a := by
    have hre := congrArg Complex.re hfin_formula
    rw [hfin_S₀] at hre
    simpa using hre
  have horb_pos : 0 < Fintype.card (MulAction.orbit G j₀) :=
    @Fintype.card_pos _ _ ⟨⟨j₀, ⟨1, one_smul G j₀⟩⟩⟩
  have hS₀_pos : 0 < S₀.card := by
    have hpos_r : (0 : ℝ) < (S₀.card : ℝ) := by
      rw [hS₀_real]
      exact mul_pos (Nat.cast_pos.mpr horb_pos) ha_pos
    exact Nat.cast_pos.mp hpos_r
  have hS₀_two_le : 2 ≤ S₀.card := by
    obtain ⟨m, hm_eq⟩ := hχ.exists_nat_charInner_subgroup_one (MulAction.stabilizer G j₀)
    have hfin_dm : S₀.card = d * m := by
      have h1 := finrank_cyclicSubspace G hχ f i₀ j₀
      rw [hfin_S₀, hd_eq, hm_eq] at h1
      have h1' : (S₀.card : ℂ) = ((d * m : ℕ) : ℂ) := by
        push_cast
        exact h1
      exact Nat.cast_injective h1'
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq0 : m = 0 := by omega
      rw [hfin_dm, hm_eq0, mul_zero] at hS₀_pos
      exact Nat.lt_irrefl 0 hS₀_pos
    nlinarith
  have hS₀_lt : S₀.card < Fintype.card (MulAction.orbit G j₀) := by
    have hlt_r : (S₀.card : ℝ) < (Fintype.card (MulAction.orbit G j₀) : ℝ) := by
      rw [hS₀_real]
      nlinarith [show (0 : ℝ) < (Fintype.card (MulAction.orbit G j₀) : ℝ) from
        Nat.cast_pos.mpr horb_pos]
    exact Nat.cast_lt.mp hlt_r
  have hex_s₀ : ∃ s₀ ∈ MulAction.orbit G j₀, s₀ ∉ S₀ := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.filter fun y : α ↦ y ∈ MulAction.orbit G j₀) ⊆ S₀ :=
      fun y hy ↦ hall y (Finset.mem_filter.mp hy).2
    have hcard_le := Finset.card_le_card hsub
    rw [← Fintype.card_subtype] at hcard_le
    have hcard_eq :
        Fintype.card {y : α // y ∈ MulAction.orbit G j₀} =
          Fintype.card (MulAction.orbit G j₀) :=
      Fintype.card_congr (Equiv.refl _)
    omega
  obtain ⟨s₀, hs₀_orb, hs₀_not⟩ := hex_s₀
  let r : ℝ := Real.sqrt a
  let t : ℝ := Real.sqrt (1 - a)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr ha_pos
  have hr_sq : r ^ 2 = a := Real.sq_sqrt ha_pos.le
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht_sq : t ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  let e : S₀ → CartesianSpace α V := fun s ↦ ((r : ℂ)⁻¹) • symmBasisVec G χ f i₀ s.1
  let z : S₀ → CartesianSpace α V := fun s ↦ e s - (r : ℂ) • stdBasisVec f i₀ s.1
  let u : S₀ → CartesianSpace α V := fun s ↦ ((t : ℂ)⁻¹) • z s
  have he_inner_std : ∀ (s : S₀) (y : α),
      ⟪e s, stdBasisVec f i₀ y⟫_ℂ =
        (r : ℂ)⁻¹ * ⟪symmBasisVec G χ f i₀ s.1, symmBasisVec G χ f i₀ y⟫_ℂ := fun s y ↦ by
    simp only [e, inner_smul_left, map_inv₀, Complex.conj_ofReal,
      inner_symmBasisVec_stdBasisVec G hχ]
  have he_self : ∀ s : S₀,
      ⟪symmBasisVec G χ f i₀ s.1, symmBasisVec G χ f i₀ s.1⟫_ℂ = (r : ℂ) ^ 2 := by
    intro s
    have h1 : ⟪symmBasisVec G χ f i₀ s.1, symmBasisVec G χ f i₀ s.1⟫_ℂ =
        ((‖symmBasisVec G χ f i₀ s.1‖ ^ 2 : ℝ) : ℂ) := by simp
    have hsr : ‖symmBasisVec G χ f i₀ s.1‖ ^ 2 = r ^ 2 :=
      (ha_orbit s.1 (Finset.mem_filter.mp s.2).2.1).trans hr_sq.symm
    rw [h1]
    exact_mod_cast hsr
  have he_inner_diag : ∀ s : S₀, ⟪e s, stdBasisVec f i₀ s.1⟫_ℂ = (r : ℂ) := by
    intro s
    rw [he_inner_std, he_self]
    field_simp [hr_ne]
  have he_inner_off : ∀ {s s' : S₀}, s ≠ s' → ⟪e s, stdBasisVec f i₀ s'.1⟫_ℂ = 0 := by
    intro s s' hne
    rw [he_inner_std, hS_orth (fun h ↦ hne (hι₀_inj h)), mul_zero]
  have he_orth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro s s'
    simp only [e, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
    by_cases h : s = s'
    · subst h
      rw [ite_eq_left rfl, he_self]
      field_simp [hr_ne]
    · rw [ite_eq_right (fun h' ↦ h h'), hS_orth (fun h' ↦ h (hι₀_inj h')), mul_zero, mul_zero]
  have hz_inner : ∀ s s' : S₀,
      ⟪z s, z s'⟫_ℂ = if s = s' then ((t : ℂ) ^ 2) else 0 := by
    intro s s'
    have hz_expand : ⟪z s, z s'⟫_ℂ =
        ⟪e s, e s'⟫_ℂ - (r : ℂ) * ⟪e s, stdBasisVec f i₀ s'.1⟫_ℂ -
          ((r : ℂ) * ⟪stdBasisVec f i₀ s.1, e s'⟫_ℂ -
            (r : ℂ) * ((r : ℂ) * ⟪stdBasisVec f i₀ s.1, stdBasisVec f i₀ s'.1⟫_ℂ)) := by
      have h1 : ⟪z s, z s'⟫_ℂ =
          ⟪e s, e s'⟫_ℂ - ⟪e s, (r : ℂ) • stdBasisVec f i₀ s'.1⟫_ℂ -
            (⟪(r : ℂ) • stdBasisVec f i₀ s.1, e s'⟫_ℂ -
              ⟪(r : ℂ) • stdBasisVec f i₀ s.1, (r : ℂ) • stdBasisVec f i₀ s'.1⟫_ℂ) := by
        dsimp [z]
        rw [inner_sub_left, inner_sub_right, inner_sub_right]
      rw [h1]
      congr 1
      · congr 1
        rw [inner_smul_right]
      · congr 1
        · rw [inner_smul_left, Complex.conj_ofReal]
        · rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have h_es_es' : ⟪e s, e s'⟫_ℂ = if s = s' then 1 else 0 :=
      (orthonormal_iff_ite.mp he_orth) s s'
    have h_fs_es' : ⟪stdBasisVec f i₀ s.1, e s'⟫_ℂ = star ⟪e s', stdBasisVec f i₀ s.1⟫_ℂ :=
      (inner_conj_symm _ _).symm
    have h_fs_fs' : ⟪stdBasisVec f i₀ s.1, stdBasisVec f i₀ s'.1⟫_ℂ = if s = s' then 1 else 0 := by
      rw [inner_stdBasisVec]
      by_cases h : s = s'
      · subst h
        simp
      · have hval : s.1 ≠ s'.1 := fun hv ↦ h (Subtype.ext hv)
        simp [h, hval]
    rw [hz_expand, h_es_es', h_fs_es', h_fs_fs']
    by_cases h : s = s'
    · subst h
      simp only [↓reduceIte, he_inner_diag, Complex.star_def, Complex.conj_ofReal]
      have ht_r : (t : ℂ) ^ 2 = 1 - (r : ℂ) ^ 2 := by
        have ht1 : t ^ 2 = 1 - r ^ 2 := by linarith
        exact_mod_cast ht1
      rw [ht_r]
      ring
    · simp [h, he_inner_off h, he_inner_off (Ne.symm h)]
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro s s'
    simp only [u, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, hz_inner]
    by_cases h : s = s'
    · subst h
      simp only [↓reduceIte]
      field_simp [ht_ne]
    · simp [h]
  have hbessel := hu_orth.sum_inner_products_le (s := Finset.univ) (x := stdBasisVec f i₀ s₀)
  have hnorm_s₀ : ‖stdBasisVec f i₀ s₀‖ ^ 2 = 1 := by
    have h1 : ((‖stdBasisVec f i₀ s₀‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have h2 : ((‖stdBasisVec f i₀ s₀‖ ^ 2 : ℝ) : ℂ) =
          ⟪stdBasisVec f i₀ s₀, stdBasisVec f i₀ s₀⟫_ℂ := by
        simp
      rw [h2, inner_stdBasisVec]
      simp
    exact_mod_cast h1
  rw [hnorm_s₀] at hbessel
  have hu_s₀ : ∀ s : S₀,
      ‖⟪u s, stdBasisVec f i₀ s₀⟫_ℂ‖ ^ 2 =
        (1 - a)⁻¹ * ‖⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ‖ ^ 2 := by
    intro s
    have hs_ne : s.1 ≠ s₀ := fun h ↦ hs₀_not (h ▸ s.2)
    have hfs_s₀ : ⟪stdBasisVec f i₀ s.1, stdBasisVec f i₀ s₀⟫_ℂ = 0 := by
      rw [inner_stdBasisVec]
      simp [hs_ne]
    have hzu : ⟪u s, stdBasisVec f i₀ s₀⟫_ℂ =
        (t : ℂ)⁻¹ * ⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ := by
      simp only [u, z, e, inner_smul_left, inner_sub_left, map_inv₀, Complex.conj_ofReal,
        hfs_s₀, mul_zero, sub_zero, inner_symmBasisVec_stdBasisVec G hχ]
    rw [hzu, norm_mul, mul_pow, norm_inv, Complex.norm_of_nonneg ht_pos.le, inv_pow, ht_sq]
  simp_rw [hu_s₀, ← Finset.mul_sum] at hbessel
  have hbS₀_apply : ∀ s : S₀,
      (bS₀ s : CartesianSpace α V) = symmBasisVec G χ f i₀ s.1 := fun s ↦ by
    simp [bS₀, Module.Basis.span_apply]
  have hs₀_mem : symmBasisVec G χ f i₀ s₀ ∈ cyclicSubspace G χ f i₀ j₀ := by
    rcases hs₀_orb with ⟨σ, rfl⟩
    exact symmBasisVec_smul_mem_cyclicSubspace G χ f i₀ j₀ σ
  let w₀ : cyclicSubspace G χ f i₀ j₀ := ⟨symmBasisVec G χ f i₀ s₀, hs₀_mem⟩
  have hw₀_exp : symmBasisVec G χ f i₀ s₀ =
      ∑ s' : S₀, ⟪e s', symmBasisVec G χ f i₀ s₀⟫_ℂ • e s' := by
    have hsum : symmBasisVec G χ f i₀ s₀ =
        ∑ s' : S₀, (bS₀.repr w₀) s' • symmBasisVec G χ f i₀ s'.1 := by
      have h1 := congrArg Subtype.val (bS₀.sum_repr w₀).symm
      simpa [w₀, Submodule.coe_sum, Submodule.coe_smul_of_tower, hbS₀_apply] using h1
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hinner_s := congrArg (fun x ↦ ⟪e s, x⟫_ℂ) hsum
    simp only [inner_sum, inner_smul_right] at hinner_s
    have hdiag_e : ⟪e s, symmBasisVec G χ f i₀ s.1⟫_ℂ = (r : ℂ) := by
      simp only [e, inner_smul_left, map_inv₀, Complex.conj_ofReal]
      rw [← he_inner_std]
      exact he_inner_diag s
    have hsingle :
        ∑ s' : S₀, (bS₀.repr w₀) s' * ⟪e s, symmBasisVec G χ f i₀ s'.1⟫_ℂ =
        (bS₀.repr w₀) s * (r : ℂ) := by
      rw [← hdiag_e]
      refine Finset.sum_eq_single s (fun s' _ hs's ↦ ?_)
        (fun hs_univ ↦ (hs_univ (Finset.mem_univ s)).elim)
      have hes' : ⟪e s, symmBasisVec G χ f i₀ s'.1⟫_ℂ = 0 := by
        simp only [e, inner_smul_left, map_inv₀, Complex.conj_ofReal]
        rw [← he_inner_std]
        exact he_inner_off hs's.symm
      rw [hes', mul_zero]
    rw [hsingle] at hinner_s
    have hcoeff : (bS₀.repr w₀) s = ⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ * (r : ℂ)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hr_ne, hinner_s]
    rw [hcoeff]
    simp only [e, smul_smul]
  have hparseval : ∑ s : S₀, ‖⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ‖ ^ 2 = a := by
    have hself : (‖symmBasisVec G χ f i₀ s₀‖ ^ 2 : ℂ) =
        ∑ s : S₀, (‖⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ‖ ^ 2 : ℂ) := by
      have hnorm_inner :
          (‖symmBasisVec G χ f i₀ s₀‖ ^ 2 : ℂ) =
          ⟪symmBasisVec G χ f i₀ s₀, symmBasisVec G χ f i₀ s₀⟫_ℂ := by
        simp
      rw [hnorm_inner]
      conv_lhs => rw [hw₀_exp]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [inner_smul_left, ← hw₀_exp]
      have hsingle :
          ∑ s' : S₀, ⟪e s', symmBasisVec G χ f i₀ s₀⟫_ℂ * ⟪e s, e s'⟫_ℂ =
          ⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ := by
        rw [Finset.sum_eq_single s (fun s' _ hs's ↦ ?_)
          (fun hs_univ ↦ (hs_univ (Finset.mem_univ s)).elim)]
        · rw [(orthonormal_iff_ite.mp he_orth) s s, ite_eq_left rfl, mul_one]
        · rw [(orthonormal_iff_ite.mp he_orth) s s', ite_eq_right (fun h ↦ hs's.symm h), mul_zero]
      have hsum_r : ⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ =
          ⟪e s, ∑ s' : S₀, ⟪e s', symmBasisVec G χ f i₀ s₀⟫_ℂ • e s'⟫_ℂ := by
        rw [← hw₀_exp]
      have hrhs : ⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ =
          ∑ s' : S₀, ⟪e s', symmBasisVec G χ f i₀ s₀⟫_ℂ * ⟪e s, e s'⟫_ℂ := by
        rw [hsum_r, inner_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [inner_smul_right]
      calc star ⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ * ⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ
          = star ⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ *
              ∑ s' : S₀, ⟪e s', symmBasisVec G χ f i₀ s₀⟫_ℂ * ⟪e s, e s'⟫_ℂ := by
              rw [← hrhs]
        _ = star ⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ * ⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ := by
              rw [hsingle]
        _ = (Complex.normSq ⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ : ℂ) :=
              (Complex.normSq_eq_conj_mul_self).symm
        _ = (‖⟪e s, symmBasisVec G χ f i₀ s₀⟫_ℂ‖ ^ 2 : ℂ) := by
              exact_mod_cast Complex.normSq_eq_norm_sq _
    have ha_s₀ : (‖symmBasisVec G χ f i₀ s₀‖ ^ 2 : ℂ) = (a : ℂ) := by
      exact_mod_cast ha_orbit s₀ hs₀_orb
    rw [ha_s₀] at hself
    exact_mod_cast hself.symm
  rw [hparseval] at hbessel
  have h1a_pos : 0 < 1 - a := by linarith
  have hmul_le : (1 - a) * ((1 - a)⁻¹ * a) ≤ (1 - a) * 1 :=
    mul_le_mul_of_nonneg_left hbessel h1a_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ h1a_pos.ne', one_mul, mul_one] at hmul_le
  linarith

end NormObstruction

/-! ### Two-Transitive Subgroups, $S_m$, and $A_m$ -/

section TwoTransitive

variable {ι α : Type*} [Fintype ι] [Fintype α]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The standard permutation character $\chi_{\mathrm{std}}(g) = |\mathrm{Fix}(g)| - 1$ of a
subgroup $G \le \mathrm{Perm}(\alpha)$. -/
def stdPermChar [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (g : G) : ℂ :=
  (Fintype.card {x : α // g.1 x = x} : ℂ) - 1

theorem stdPermChar_apply [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (g : G) :
    stdPermChar G g = (Fintype.card {x : α // g.1 x = x} : ℂ) - 1 :=
  rfl

@[simp]
theorem stdPermChar_one [DecidableEq α] (G : Subgroup (Equiv.Perm α)) :
    stdPermChar G 1 = (Fintype.card α : ℂ) - 1 := by
  simp [stdPermChar]

private lemma card_ne_eq {β : Type*} [Fintype β] [DecidableEq β] (x₀ : β) :
    Fintype.card {x : β // x ≠ x₀} = Fintype.card β - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ x₀),
    Finset.card_univ]

private lemma isIrreducibleCharacter_stdPermChar_fin {m : ℕ} (hm : 3 ≤ m)
    (G : Subgroup (Equiv.Perm (Fin m))) (h2t : MulAction.IsMultiplyPretransitive G (Fin m) 2) :
    IsIrreducibleCharacter G (stdPermChar G) := by
  classical
  let W : Submodule ℂ (Fin m → ℂ) :=
    { carrier := {v : Fin m → ℂ | ∑ x : Fin m, v x = 0}
      add_mem' := fun {u v} hu hv ↦ by
        change ∑ x, (u x + v x) = 0
        rw [Finset.sum_add_distrib, hu, hv, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {v} hv ↦ by
        change ∑ x, c * v x = 0
        rw [← Finset.mul_sum, hv, mul_zero] }
  let ρ : Representation ℂ G W :=
    { toFun := fun g ↦
        { toFun := fun v ↦ ⟨fun x ↦ v.1 (g⁻¹.1 x), by
            change ∑ x : Fin m, v.1 (g⁻¹.1 x) = 0
            rw [Equiv.sum_comp g⁻¹.1 v.1]
            exact v.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_one' := by
        ext v x
        rfl
      map_mul' := fun g h ↦ by
        ext v x
        simp [Equiv.Perm.mul_apply] }
  let x₀ : Fin m := ⟨0, by omega⟩
  let e : {x : Fin m // x ≠ x₀} → W := fun y ↦
    ⟨(Pi.single y.1 1 : Fin m → ℂ) - (Pi.single x₀ 1 : Fin m → ℂ), by
      change ∑ x : Fin m, ((Pi.single y.1 1 : Fin m → ℂ) x - (Pi.single x₀ 1 : Fin m → ℂ) x) = 0
      rw [Finset.sum_sub_distrib]
      simp⟩
  have he_li : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc y
    have hval := congrArg (fun w : W ↦ w.1 y.1) hc
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, e, Pi.sub_apply,
      Pi.single_apply, y.2, ↓reduceIte, sub_zero] at hval
    have hsingle :
        ∑ z : {x : Fin m // x ≠ x₀}, c z * (if y.1 = z.1 then (1 : ℂ) else 0) = c y := by
      rw [Fintype.sum_eq_single y fun z hzy ↦ by
        have hne : y.1 ≠ z.1 := fun hv ↦ hzy (Subtype.ext hv.symm)
        simp [hne]]
      simp
    rwa [hsingle] at hval
  have he_span : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
    intro w _
    have hw_eq : w = ∑ y : {x : Fin m // x ≠ x₀}, w.1 y.1 • e y := by
      ext z
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, e, Pi.sub_apply, Pi.single_apply]
      by_cases hzx₀ : z = x₀
      · rw [hzx₀]
        have hy_ne : ∀ y : {x : Fin m // x ≠ x₀}, x₀ ≠ y.1 := fun y h ↦ y.2 h.symm
        simp only [hy_ne, ↓reduceIte, zero_sub, mul_neg, mul_one, Finset.sum_neg_distrib]
        have hsum0 : w.1 x₀ + ∑ y : {x : Fin m // x ≠ x₀}, w.1 y.1 = 0 := by
          have hall : ∑ x : Fin m, w.1 x = 0 := w.2
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)] at hall
          have herase :
              ∑ x ∈ Finset.univ.erase x₀, w.1 x = ∑ y : {x : Fin m // x ≠ x₀}, w.1 y.1 :=
            Finset.sum_subtype (Finset.univ.erase x₀) (fun _ ↦ by simp) (fun x ↦ w.1 x)
          rw [herase] at hall
          exact hall
        exact eq_neg_of_add_eq_zero_left hsum0
      · let y₀ : {x : Fin m // x ≠ x₀} := ⟨z, hzx₀⟩
        have hsingle :
            ∑ y : {x : Fin m // x ≠ x₀},
              w.1 y.1 * ((if z = y.1 then (1 : ℂ) else 0) - if z = x₀ then 1 else 0) =
            w.1 y₀ := by
          rw [Fintype.sum_eq_single y₀ fun y hyy₀ ↦ by
            have hne : z ≠ y.1 := fun hv ↦ hyy₀ (Subtype.ext hv.symm)
            simp [hne, hzx₀]]
          simp [y₀, hzx₀]
        simpa [y₀, hzx₀] using hsingle.symm
    rw [hw_eq]
    exact Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  let b : Module.Basis {x : Fin m // x ≠ x₀} ℂ W := Module.Basis.mk he_li he_span
  have hb_apply : ∀ y : {x : Fin m // x ≠ x₀}, b y = e y := fun y ↦
    Module.Basis.mk_apply he_li he_span y
  have hnt : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
    have hlt : 1 < Fintype.card {x : Fin m // x ≠ x₀} := by
      rw [card_ne_eq x₀, Fintype.card_fin]
      omega
    obtain ⟨y₁⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card {x : Fin m // x ≠ x₀})
    have hmem : b y₁ ∈ (⊥ : Subrepresentation ρ).toSubmodule :=
      h.symm ▸ (trivial : b y₁ ∈ (⊤ : Subrepresentation ρ).toSubmodule)
    exact (b.ne_zero y₁) hmem
  have : Nontrivial (Subrepresentation ρ) := hnt
  refine ⟨W, inferInstance, inferInstance, Module.Finite.of_basis b, ρ, ⟨fun S ↦ ?_⟩, ?_⟩
  · by_cases hS_bot : S = ⊥
    · exact Or.inl hS_bot
    · right
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = ⊤
      rw [eq_top_iff]
      have hS_ne_bot : S.toSubmodule ≠ ⊥ := fun h ↦
        hS_bot (Subrepresentation.toSubmodule_injective h)
      obtain ⟨w, hwS, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne_bot
      have hex_ne : ∃ a b : Fin m, w.1 a ≠ 0 ∧ a ≠ b := by
        have hex_pair : ∃ a b : Fin m, w.1 a ≠ w.1 b := by
          by_contra hall
          push Not at hall
          have hconst : ∀ x : Fin m, w.1 x = w.1 x₀ := fun x ↦ hall x x₀
          have hsum : ∑ x : Fin m, w.1 x = (m : ℂ) * w.1 x₀ := by
            simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [w.2] at hsum
          have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hx₀0 : w.1 x₀ = 0 := (mul_eq_zero.mp hsum.symm).resolve_left hm_ne
          apply hw0
          ext x
          rw [hconst x, hx₀0]
          rfl
        obtain ⟨a, b, hab⟩ := hex_pair
        have hne : a ≠ b := fun h ↦ hab (by rw [h])
        by_cases ha0 : w.1 a = 0
        · exact ⟨b, a, fun hb0 ↦ hab (ha0.trans hb0.symm), hne.symm⟩
        · exact ⟨a, b, ha0, hne⟩
      obtain ⟨a₀, b₀, ha₀_ne0, ha₀b₀_ne⟩ := hex_ne
      have h2t' := MulAction.isMultiplyPretransitive_two_iff.mp h2t
      let vc : Fin m → W := fun c ↦
        ⟨fun x : Fin m ↦ if x = c then (m : ℂ) - 1 else -1, by
          change ∑ x : Fin m, (if x = c then (m : ℂ) - 1 else -1) = 0
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
          have herase :
              ∑ x ∈ Finset.univ.erase c, (if x = c then (m : ℂ) - 1 else -1) =
              -((m : ℂ) - 1) := by
            have hcongr :
                ∑ x ∈ Finset.univ.erase c, (if x = c then (m : ℂ) - 1 else -1) =
                ∑ _x ∈ Finset.univ.erase c, (-1 : ℂ) :=
              Finset.sum_congr rfl fun x hx ↦ ite_eq_right (fun h ↦ (Finset.mem_erase.mp hx).1 h)
            rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
            ring
          rw [ite_eq_left rfl, herase]
          ring⟩
      have hvc_mem : ∀ c : Fin m, vc c ∈ S.toSubmodule := by
        intro c
        obtain ⟨d, hcd⟩ : ∃ d : Fin m, c ≠ d := by
          have hlt : 1 < (Finset.univ.erase c).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase c).card)
          exact ⟨d, (Finset.mem_erase.mp hd).1.symm⟩
        obtain ⟨g, hgc, _⟩ := h2t' c d a₀ b₀ hcd ha₀b₀_ne
        let w₁ : W := ρ g⁻¹ w
        have hw₁S : w₁ ∈ S.toSubmodule := S.apply_mem_toSubmodule g⁻¹ hwS
        have hw₁c_ne : w₁.1 c ≠ 0 := by
          have hc1 : w₁.1 c = w.1 a₀ := by
            change w.1 ((g⁻¹)⁻¹.1 c) = w.1 a₀
            rw [inv_inv]
            exact congrArg w.1 hgc
          rwa [hc1]
        let u : W := ∑ h : MulAction.stabilizer G c, ρ h.1 w₁
        have huS : u ∈ S.toSubmodule :=
          Submodule.sum_mem S.toSubmodule fun h _ ↦ S.apply_mem_toSubmodule h.1 hw₁S
        have hu_c : u.1 c = (Fintype.card (MulAction.stabilizer G c) : ℂ) * w₁.1 c := by
          simp only [u, Submodule.coe_sum]
          rw [Finset.sum_apply]
          have hterm : ∀ h : MulAction.stabilizer G c, (ρ h.1 w₁).1 c = w₁.1 c := by
            intro h
            have hinv : h⁻¹.1.1 c = c := inv_smul_eq_iff.mpr h.2.symm
            change w₁.1 (h⁻¹.1.1 c) = w₁.1 c
            rw [hinv]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hu_off : ∀ x y : Fin m, x ≠ c → y ≠ c → u.1 x = u.1 y := by
          intro x y hxc hyc
          obtain ⟨k, hkc, hkx⟩ := h2t' c x c y hxc.symm hyc.symm
          let hk_stab : MulAction.stabilizer G c := ⟨k, hkc⟩
          have hu_inv : ρ k u = u := by
            simp only [u, map_sum]
            refine Fintype.sum_equiv (Equiv.mulLeft hk_stab) _ _ fun h ↦ ?_
            rw [← mul_apply_eq_comp, ← map_mul]
            rfl
          have hval := congrArg (fun z : W ↦ z.1 y) hu_inv
          have hly : (ρ k u).1 y = u.1 x := by
            change u.1 (k⁻¹.1 y) = u.1 x
            change k.1 x = y at hkx
            have hinv_y : k⁻¹.1 y = x := by
              rw [← hkx, Subgroup.coe_inv, Equiv.Perm.inv_def, k.1.symm_apply_apply]
            rw [hinv_y]
          rw [hly] at hval
          exact hval
        have hsum_d : u.1 c + ((m : ℂ) - 1) * u.1 d = 0 := by
          have hall : ∑ x : Fin m, u.1 x = 0 := u.2
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)] at hall
          have herase :
              ∑ x ∈ Finset.univ.erase c, u.1 x = ((m : ℂ) - 1) * u.1 d := by
            have hcongr :
                ∑ x ∈ Finset.univ.erase c, u.1 x =
                ∑ _x ∈ Finset.univ.erase c, u.1 d :=
              Finset.sum_congr rfl fun x hx ↦ hu_off x d (Finset.mem_erase.mp hx).1 hcd.symm
            rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega),
              Nat.cast_one]
          linear_combination hall - herase
        have huc_ne : u.1 c ≠ 0 := by
          rw [hu_c]
          have hstab_ne : (Fintype.card (MulAction.stabilizer G c) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨⟨1, one_smul G c⟩⟩)
          exact mul_ne_zero hstab_ne hw₁c_ne
        have hscale_ne : -u.1 d ≠ 0 := by
          intro h0
          have hud0 : u.1 d = 0 := neg_eq_zero.mp h0
          rw [hud0, mul_zero, add_zero] at hsum_d
          exact huc_ne hsum_d
        have hvec_eq : vc c = (-u.1 d)⁻¹ • u := by
          ext x
          simp only [vc, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
          by_cases hxc : x = c
          · subst hxc
            rw [ite_eq_left rfl, eq_inv_mul_iff_mul_eq₀ hscale_ne]
            linear_combination -hsum_d
          · rw [ite_eq_right hxc, hu_off x d hxc hcd.symm, eq_inv_mul_iff_mul_eq₀ hscale_ne]
            ring
        rw [hvec_eq]
        exact S.toSubmodule.smul_mem _ huS
      have hbasis_mem : ∀ y : {x : Fin m // x ≠ x₀}, b y ∈ S.toSubmodule := by
        intro y
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hdiff : (m : ℂ) • b y = vc y.1 - vc x₀ := by
          ext x
          rw [hb_apply]
          simp only [vc, Submodule.coe_smul_of_tower, Submodule.coe_sub, Pi.smul_apply,
            Pi.sub_apply, smul_eq_mul, e, Pi.single_apply]
          by_cases hxy : x = y.1
          · subst hxy
            rw [ite_eq_left rfl, ite_eq_right y.2, ite_eq_left rfl, ite_eq_right y.2]
            ring
          · by_cases hxx₀ : x = x₀
            · subst hxx₀
              rw [ite_eq_right hxy, ite_eq_left rfl, ite_eq_right hxy, ite_eq_left rfl]
              ring
            · rw [ite_eq_right hxy, ite_eq_right hxx₀, ite_eq_right hxy, ite_eq_right hxx₀]
              ring
        have hsub_mem : (m : ℂ) • b y ∈ S.toSubmodule := by
          rw [hdiff]
          exact S.toSubmodule.sub_mem (hvc_mem y.1) (hvc_mem x₀)
        simpa [hm_ne] using S.toSubmodule.smul_mem (m : ℂ)⁻¹ hsub_mem
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      exact hbasis_mem y
  · ext g
    rw [Representation.character, LinearMap.trace_eq_matrix_trace (b := b), Matrix.trace]
    have hdiag : ∀ y : {x : Fin m // x ≠ x₀},
        Matrix.diag (LinearMap.toMatrix b b (ρ g)) y =
          (if g⁻¹.1 y.1 = y.1 then (1 : ℂ) else 0) -
            (if g⁻¹.1 y.1 = x₀ then (1 : ℂ) else 0) := by
      intro y
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
      have hrepr : ρ g (b y) = ∑ z : {x : Fin m // x ≠ x₀}, (b.repr (ρ g (b y))) z • b z :=
        (b.sum_repr (ρ g (b y))).symm
      have hval := congrArg (fun w : W ↦ w.1 y.1) hrepr
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
      rw [Finset.sum_apply] at hval
      simp only [Pi.smul_apply, smul_eq_mul] at hval
      have hsingle :
          ∑ z : {x : Fin m // x ≠ x₀}, (b.repr (ρ g (b y))) z * (b z).1 y.1 =
          (b.repr (ρ g (b y))) y * (b y).1 y.1 := by
        refine Fintype.sum_eq_single y fun z hzy ↦ ?_
        have hne : y.1 ≠ z.1 := fun hv ↦ hzy (Subtype.ext hv.symm)
        simp [hb_apply, e, y.2, hne]
      have hby : (b y).1 y.1 = 1 := by
        simp [hb_apply, e, y.2]
      rw [hsingle, hby, mul_one] at hval
      rw [← hval, hb_apply]
      change (e y).1 (g⁻¹.1 y.1) = _
      simp [e, Pi.single_apply]
    simp_rw [hdiag, Finset.sum_sub_distrib]
    have hfix_inv :
        (∑ y : {x : Fin m // x ≠ x₀}, if g⁻¹.1 y.1 = y.1 then (1 : ℂ) else 0) +
          (if g⁻¹.1 x₀ = x₀ then (1 : ℂ) else 0) =
        (Fintype.card {x : Fin m // g.1 x = x} : ℂ) := by
      have hsum_all :
          (∑ x : Fin m, if g⁻¹.1 x = x then (1 : ℂ) else 0) =
          (∑ y : {x : Fin m // x ≠ x₀}, if g⁻¹.1 y.1 = y.1 then (1 : ℂ) else 0) +
            (if g⁻¹.1 x₀ = x₀ then (1 : ℂ) else 0) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀), add_comm]
        congr 1
        exact Finset.sum_subtype (Finset.univ.erase x₀) (fun _ ↦ by simp)
          (fun x ↦ if g⁻¹.1 x = x then (1 : ℂ) else 0)
      rw [← hsum_all]
      have hinv : g⁻¹.1 = g.1.symm := by
        rw [Subgroup.coe_inv, Equiv.Perm.inv_def]
      have hcard_eq :
          Fintype.card {x : Fin m // g⁻¹.1 x = x} = Fintype.card {x : Fin m // g.1 x = x} := by
        refine Fintype.card_congr
          { toFun := fun x ↦ ⟨x.1, by
              have hx : g⁻¹.1 x.1 = x.1 := x.2
              calc g.1 x.1 = g.1 (g⁻¹.1 x.1) := congrArg g.1 hx.symm
                _ = g.1 (g.1.symm x.1) :=
                    congrArg (fun f : Equiv.Perm (Fin m) ↦ g.1 (f x.1)) hinv
                _ = x.1 := g.1.apply_symm_apply x.1⟩
            invFun := fun x ↦ ⟨x.1, by
              have hx : g.1 x.1 = x.1 := x.2
              calc g⁻¹.1 x.1 = g⁻¹.1 (g.1 x.1) := congrArg g⁻¹.1 hx.symm
                _ = g.1.symm (g.1 x.1) :=
                    congrArg (fun f : Equiv.Perm (Fin m) ↦ f (g.1 x.1)) hinv
                _ = x.1 := g.1.symm_apply_apply x.1⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [← hcard_eq, Fintype.card_subtype, Finset.sum_boole]
    have hx₀_sum :
        (∑ y : {x : Fin m // x ≠ x₀}, if g⁻¹.1 y.1 = x₀ then (1 : ℂ) else 0) +
          (if g⁻¹.1 x₀ = x₀ then (1 : ℂ) else 0) = 1 := by
      have hsum_all :
          (∑ x : Fin m, if g⁻¹.1 x = x₀ then (1 : ℂ) else 0) =
          (∑ y : {x : Fin m // x ≠ x₀}, if g⁻¹.1 y.1 = x₀ then (1 : ℂ) else 0) +
            (if g⁻¹.1 x₀ = x₀ then (1 : ℂ) else 0) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀), add_comm]
        congr 1
        exact Finset.sum_subtype (Finset.univ.erase x₀) (fun _ ↦ by simp)
          (fun x ↦ if g⁻¹.1 x = x₀ then (1 : ℂ) else 0)
      rw [← hsum_all]
      have huniq :
          ∑ x : Fin m, (if g⁻¹.1 x = x₀ then (1 : ℂ) else 0) = 1 := by
        rw [Fintype.sum_eq_single (g.1 x₀) fun x hx ↦ ?_]
        · have hcancel : g⁻¹.1 (g.1 x₀) = x₀ := by
            rw [Subgroup.coe_inv, Equiv.Perm.inv_def, g.1.symm_apply_apply]
          rw [ite_eq_left hcancel]
        · have hne : g⁻¹.1 x ≠ x₀ := by
            intro heq
            apply hx
            rw [← heq, Subgroup.coe_inv, Equiv.Perm.inv_def, g.1.apply_symm_apply]
          rw [ite_eq_right hne]
      rw [huniq]
    rw [stdPermChar_apply]
    symm
    calc
      (∑ y : {x : Fin m // x ≠ x₀}, (if g⁻¹.1 y.1 = y.1 then (1 : ℂ) else 0)) -
          (∑ y : {x : Fin m // x ≠ x₀}, (if g⁻¹.1 y.1 = x₀ then (1 : ℂ) else 0)) =
        ((∑ y : {x : Fin m // x ≠ x₀}, (if g⁻¹.1 y.1 = y.1 then (1 : ℂ) else 0)) +
            (if g⁻¹.1 x₀ = x₀ then (1 : ℂ) else 0)) -
          ((∑ y : {x : Fin m // x ≠ x₀}, (if g⁻¹.1 y.1 = x₀ then (1 : ℂ) else 0)) +
            (if g⁻¹.1 x₀ = x₀ then (1 : ℂ) else 0)) := by ring
      _ = (Fintype.card {x : Fin m // g.1 x = x} : ℂ) - 1 := by rw [hfix_inv, hx₀_sum]

/-- For $|\alpha| \ge 3$ and any $2$-transitive subgroup $G \le \mathrm{Perm}(\alpha)$, the
standard character $\chi_{\mathrm{std}}(g) = |\mathrm{Fix}(g)| - 1$ is an irreducible complex
character of $G$ (realized on the reflection hyperplane $\{v : \alpha \to \mathbb{C} \mid
\sum_x v(x) = 0\}$). -/
theorem isIrreducibleCharacter_stdPermChar [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    (hm : 3 ≤ Fintype.card α) (h2t : MulAction.IsMultiplyPretransitive G α 2) :
    IsIrreducibleCharacter G (stdPermChar G) := by
  let m := Fintype.card α
  let e : α ≃ Fin m := Fintype.equivFin α
  let φ : Equiv.Perm α ≃* Equiv.Perm (Fin m) := Equiv.permCongrHom e
  let G' : Subgroup (Equiv.Perm (Fin m)) := G.map φ.toMonoidHom
  have h2t' : MulAction.IsMultiplyPretransitive G' (Fin m) 2 := by
    rw [MulAction.isMultiplyPretransitive_two_iff] at h2t ⊢
    intro x₁ x₂ y₁ y₂ hx hy
    obtain ⟨g, hg1, hg2⟩ := h2t (e.symm x₁) (e.symm x₂) (e.symm y₁) (e.symm y₂)
      (e.symm.injective.ne hx) (e.symm.injective.ne hy)
    refine ⟨⟨φ g.1, Subgroup.mem_map.mpr ⟨g.1, g.2, rfl⟩⟩, ?_, ?_⟩
    · change g.1 (e.symm x₁) = e.symm y₁ at hg1
      change e (g.1 (e.symm x₁)) = y₁
      rw [hg1, e.apply_symm_apply]
    · change g.1 (e.symm x₂) = e.symm y₂ at hg2
      change e (g.1 (e.symm x₂)) = y₂
      rw [hg2, e.apply_symm_apply]
  let ψ : G →* G' :=
    { toFun := fun g ↦ ⟨φ g.1, Subgroup.mem_map.mpr ⟨g.1, g.2, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨g', g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  have hchar : ∀ g : G, stdPermChar G g = stdPermChar G' (ψ g) := by
    intro g
    simp only [stdPermChar, ψ]
    congr 2
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨e x.1, by
          change e (g.1 (e.symm (e x.1))) = e x.1
          rw [e.symm_apply_apply, x.2]⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          have h : e (g.1 (e.symm y.1)) = y.1 := y.2
          exact e.injective (h.trans (e.apply_symm_apply y.1).symm)⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  obtain ⟨W, _, _, _, ρ', hρ'_irr, hρ'_char⟩ := isIrreducibleCharacter_stdPermChar_fin hm G' h2t'
  let ρ : Representation ℂ G W :=
    { toFun := fun g ↦ ρ' (ψ g)
      map_one' := by simp
      map_mul' := fun g h ↦ by simp }
  let liftSub : Subrepresentation ρ → Subrepresentation ρ' := fun S ↦
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule := fun g' _ hv ↦ by
        obtain ⟨g, rfl⟩ := hψ_surj g'
        exact S.apply_mem_toSubmodule g hv }
  have hnt : Nontrivial (Subrepresentation ρ) := by
    have : Nontrivial (Subrepresentation ρ') := inferInstance
    obtain ⟨A', B', hAB'⟩ := exists_pair_ne (Subrepresentation ρ')
    refine ⟨⟨⟨A'.toSubmodule, fun g _ hv ↦ A'.apply_mem_toSubmodule (ψ g) hv⟩,
      ⟨B'.toSubmodule, fun g _ hv ↦ B'.apply_mem_toSubmodule (ψ g) hv⟩, fun h ↦ hAB' ?_⟩⟩
    exact Subrepresentation.toSubmodule_injective
      (congrArg (fun T : Subrepresentation ρ ↦ T.toSubmodule) h)
  have : Nontrivial (Subrepresentation ρ) := hnt
  refine ⟨W, inferInstance, inferInstance, inferInstance, ρ, ⟨fun S ↦ ?_⟩, ?_⟩
  · rcases hρ'_irr.eq_bot_or_eq_top (liftSub S) with hbot | htop
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (congrArg (fun T : Subrepresentation ρ' ↦ T.toSubmodule) hbot))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        (congrArg (fun T : Subrepresentation ρ' ↦ T.toSubmodule) htop))
  · ext g
    rw [hchar g, hρ'_char]
    rfl

/-- Squared norm identity for the standard character of a $2$-transitive subgroup
$G \le \mathrm{Perm}(\alpha)$ ($|\alpha| \ge 3$):
$\|f_{ij}^{\chi_{\mathrm{std}}}\|^2 = \frac{|\alpha| - 1}{|\alpha|}$. -/
theorem norm_sq_symmBasisVec_stdPermChar [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G]
    (hm : 3 ≤ Fintype.card α) (h2t : MulAction.IsMultiplyPretransitive G α 2)
    (f : OrthonormalBasis ι ℂ V) (i : ι) (j : α) :
    (‖symmBasisVec G (stdPermChar G) f i j‖ ^ 2 : ℂ) =
      ((Fintype.card α : ℂ) - 1) / (Fintype.card α : ℂ) := by
  classical
  have hχ := isIrreducibleCharacter_stdPermChar G hm h2t
  rw [norm_sq_symmBasisVec G hχ f i j, stdPermChar_one]
  have h2t' := MulAction.isMultiplyPretransitive_two_iff.mp h2t
  have hidx : ((MulAction.stabilizer G j).index : ℂ) = (Fintype.card α : ℂ) := by
    have horb_card : Fintype.card (MulAction.orbit G j) = (MulAction.stabilizer G j).index := by
      rw [Fintype.card_congr (MulAction.orbitEquivQuotientStabilizer G j),
        ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    rw [← horb_card]
    congr 1
    rw [Fintype.card_subtype]
    have huniv : (Finset.univ.filter fun x : α ↦ x ∈ MulAction.orbit G j) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hxj : x = j
      · subst hxj
        exact ⟨1, one_smul G x⟩
      · have hpos : 0 < ((Finset.univ.erase j).erase x).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxj, Finset.mem_univ x⟩),
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_erase, Finset.mem_erase] at hy
        obtain ⟨g, _, hgy⟩ := h2t' y j y x hy.2.1 hy.1
        exact ⟨g, show g • j = x from hgy⟩
    rw [huniv, Finset.card_univ]
  have hinner :
      charInner (MulAction.stabilizer G j)
        (fun g : MulAction.stabilizer G j ↦ stdPermChar G g.1) 1 = 1 := by
    rw [charInner_one]
    have hstab_card_ne : (Fintype.card (MulAction.stabilizer G j) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨⟨1, one_smul G j⟩⟩)
    rw [inv_mul_eq_iff_eq_mul₀ hstab_card_ne, mul_one]
    have hfix_split : ∀ g : MulAction.stabilizer G j,
        stdPermChar G g.1 =
          (Fintype.card {y : {x : α // x ≠ j} // g.1.1 y.1 = y.1} : ℂ) := by
      intro g
      rw [stdPermChar_apply]
      have hcard_eq :
          Fintype.card {x : α // g.1.1 x = x} =
          Fintype.card {y : {x : α // x ≠ j} // g.1.1 y.1 = y.1} + 1 := by
        have h1 :
            Fintype.card {x : α // g.1.1 x = x} =
            Fintype.card ({y : {x : α // x ≠ j} // g.1.1 y.1 = y.1} ⊕ Unit) := by
          refine Fintype.card_congr
            { toFun := fun x ↦
                if hxj : x.1 = j then Sum.inr ()
                else Sum.inl ⟨⟨x.1, hxj⟩, x.2⟩
              invFun := fun s ↦ match s with
                | Sum.inl y => ⟨y.1.1, y.2⟩
                | Sum.inr () => ⟨j, g.2⟩
              left_inv := fun x ↦ by
                by_cases hxj : x.1 = j
                · simp only [hxj, ↓reduceDIte]
                  exact Subtype.ext hxj.symm
                · simp [hxj]
              right_inv := fun s ↦ by
                rcases s with y | ⟨⟩
                · simp [y.1.2]
                · simp }
        simpa using h1
      rw [hcard_eq]
      push_cast
      ring
    simp_rw [hfix_split]
    have hburnside :
        (∑ g : MulAction.stabilizer G j,
          Fintype.card {y : {x : α // x ≠ j} // g.1.1 y.1 = y.1}) =
        Fintype.card (MulAction.stabilizer G j) := by
      have hcard_sum : ∀ g : MulAction.stabilizer G j,
          Fintype.card {y : {x : α // x ≠ j} // g.1.1 y.1 = y.1} =
          ∑ y : {x : α // x ≠ j}, if g.1.1 y.1 = y.1 then 1 else 0 := fun g ↦ by
        rw [Fintype.card_subtype, Finset.sum_boole]
        simp
      simp_rw [hcard_sum]
      rw [Finset.sum_comm]
      have horb_y : ∀ y : {x : α // x ≠ j},
          (∑ g : MulAction.stabilizer G j, if g.1.1 y.1 = y.1 then 1 else 0) *
            (Fintype.card α - 1) = Fintype.card (MulAction.stabilizer G j) := by
        intro y
        let H := MulAction.stabilizer G j
        let Hy : Subgroup H :=
          { carrier := {g : H | g.1.1 y.1 = y.1}
            mul_mem' := fun {a b} ha hb ↦ by
              change (a.1.1 * b.1.1) y.1 = y.1
              rw [Equiv.Perm.mul_apply, hb, ha]
            one_mem' := rfl
            inv_mem' := fun {a} ha ↦ by
              have ha' : a.1.1 y.1 = y.1 := ha
              change (a.1.1)⁻¹ y.1 = y.1
              rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
              exact ha'.symm }
        have hsum_Hy :
            (∑ g : H, if g.1.1 y.1 = y.1 then 1 else 0) = Fintype.card Hy := by
          rw [Fintype.card_subtype, Finset.sum_boole]
          rfl
        rw [hsum_Hy]
        have hidx_Hy : Hy.index = Fintype.card α - 1 := by
          have heq_quot : (H ⧸ Hy) ≃ {x : α // x ≠ j} :=
            { toFun := Quotient.lift
                (fun g : H ↦ ⟨g.1.1 y.1, fun hxj ↦ y.2 (g.1.1.injective (hxj.trans g.2.symm))⟩)
                (fun g₁ g₂ hrel ↦ by
                  ext
                  change QuotientGroup.leftRel Hy g₁ g₂ at hrel
                  rw [QuotientGroup.leftRel_apply] at hrel
                  have hfix : (g₁⁻¹ * g₂).1.1 y.1 = y.1 := hrel
                  change (g₁.1.1)⁻¹ (g₂.1.1 y.1) = y.1 at hfix
                  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq] at hfix
                  exact hfix.symm)
              invFun := fun z ↦
                let g := Classical.choose (h2t' j y.1 j z.1 y.2.symm z.2.symm)
                have hg := Classical.choose_spec (h2t' j y.1 j z.1 y.2.symm z.2.symm)
                QuotientGroup.mk ⟨g, MulAction.mem_stabilizer_iff.mpr hg.1⟩
              left_inv := fun q ↦ by
                refine Quotient.inductionOn' q fun g ↦ ?_
                apply QuotientGroup.eq.mpr
                let z : {x : α // x ≠ j} :=
                  ⟨g.1.1 y.1, fun hxj ↦ y.2 (g.1.1.injective (hxj.trans g.2.symm))⟩
                have hg := Classical.choose_spec (h2t' j y.1 j z.1 y.2.symm z.2.symm)
                let g' : H := ⟨Classical.choose (h2t' j y.1 j z.1 y.2.symm z.2.symm),
                  MulAction.mem_stabilizer_iff.mpr hg.1⟩
                change (g'⁻¹ * g).1.1 y.1 = y.1
                rw [Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, Subgroup.coe_inv,
                  Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
                exact hg.2.symm
              right_inv := fun z ↦ by
                ext
                exact (Classical.choose_spec (h2t' j y.1 j z.1 y.2.symm z.2.symm)).2 }
          rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Fintype.card_congr heq_quot,
            card_ne_eq]
        have hlag := Subgroup.index_mul_card Hy
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hidx_Hy, mul_comm] at hlag
        exact hlag
      have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
        (fun y _ ↦ horb_y y)
      rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_ne_eq,
        mul_comm (Fintype.card α - 1)] at htot
      have hm1_pos : 0 < Fintype.card α - 1 := by omega
      exact Nat.eq_of_mul_eq_mul_right hm1_pos htot
    exact_mod_cast hburnside
  rw [hidx, hinner, mul_one]

/-- **Corollary 2.4**: for any $2$-transitive subgroup $G \le \mathrm{Perm}(\alpha)$ with
$|\alpha| \ge 3$ and $\dim V \ge 1$, the Cartesian symmetry class $V^{\chi_{\mathrm{std}}}(G)$
associated with $\chi_{\mathrm{std}}(g) = |\mathrm{Fix}(g)| - 1$ admits no $O$-basis. -/
theorem no_oBasis_stdPermChar_of_isMultiplyPretransitive [DecidableEq α] [Nonempty ι]
    (G : Subgroup (Equiv.Perm α)) [Fintype G] (hm : 3 ≤ Fintype.card α)
    (h2t : MulAction.IsMultiplyPretransitive G α 2)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] :
    ¬ HasOBasis G (stdPermChar G) f := by
  have hχ := isIrreducibleCharacter_stdPermChar G hm h2t
  have hnonlin : stdPermChar G 1 ≠ 1 := by
    rw [stdPermChar_one]
    intro h1
    have hm2 : (Fintype.card α : ℂ) = (2 : ℕ) := by linear_combination h1
    have hm2' : Fintype.card α = 2 := Nat.cast_injective hm2
    omega
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  have hsq_c := norm_sq_symmBasisVec_stdPermChar G hm h2t f i₀ j₀
  have hsq_r : ‖symmBasisVec G (stdPermChar G) f i₀ j₀‖ ^ 2 =
      ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) := by
    exact_mod_cast hsq_c
  have hm_r : (3 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_le.mpr hm
  have hm_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by linarith
  have hlo_sq : (Real.sqrt 2 / 2) ^ 2 < ‖symmBasisVec G (stdPermChar G) f i₀ j₀‖ ^ 2 := by
    rw [hsq_r, div_pow, Real.sq_sqrt (by norm_num)]
    rw [div_lt_div_iff₀ (by norm_num) hm_pos]
    linarith
  have hhi_sq : ‖symmBasisVec G (stdPermChar G) f i₀ j₀‖ ^ 2 < 1 ^ 2 := by
    rw [hsq_r, one_pow, div_lt_one hm_pos]
    linarith
  have hlo : Real.sqrt 2 / 2 < ‖symmBasisVec G (stdPermChar G) f i₀ j₀‖ := by
    nlinarith [norm_nonneg (symmBasisVec G (stdPermChar G) f i₀ j₀),
      show (0 : ℝ) ≤ Real.sqrt 2 / 2 by positivity]
  have hhi : ‖symmBasisVec G (stdPermChar G) f i₀ j₀‖ < 1 := by
    nlinarith [norm_nonneg (symmBasisVec G (stdPermChar G) f i₀ j₀)]
  exact no_oBasis_of_norm_mem_Ioo G hχ hnonlin f i₀ j₀ hlo hhi

/-- **Corollary 2.4** (symmetric group specialization): for $m = |\alpha| \ge 3$ and $\dim V \ge 1$,
$V^{\chi_{\mathrm{std}}}(S_m)$ admits no $O$-basis. -/
theorem no_oBasis_stdPermChar_top [DecidableEq α] [Nonempty ι]
    (G : Subgroup (Equiv.Perm α)) [Fintype G] (hG : G = ⊤) (hm : 3 ≤ Fintype.card α)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] :
    ¬ HasOBasis G (stdPermChar G) f := by
  subst hG
  exact no_oBasis_stdPermChar_of_isMultiplyPretransitive ⊤ hm
    (MulAction.isMultiplyPretransitive_top_perm α 2) f

/-- **Corollary 2.4** (alternating group specialization): for $m = |\alpha| \ge 4$ and
$\dim V \ge 1$, $V^{\chi_{\mathrm{std}}}(A_m)$ admits no $O$-basis. -/
theorem no_oBasis_stdPermChar_alternatingGroup [DecidableEq α] [Nonempty ι]
    (hm : 4 ≤ Fintype.card α)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] :
    ¬ HasOBasis (alternatingGroup α) (stdPermChar (alternatingGroup α)) f := by
  have := alternatingGroup.isMultiplyPretransitive (α := α)
  have h2t : MulAction.IsMultiplyPretransitive (alternatingGroup α) α 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := Nat.card α - 2)
      (by rw [Nat.card_eq_fintype_card]; omega)
      (by omega : Nat.card α - 2 ≤ Nat.card α)
  exact no_oBasis_stdPermChar_of_isMultiplyPretransitive (alternatingGroup α) (by omega) h2t f

/-- **Corollary 2.5**: for any $2$-transitive subgroup $G \le \mathrm{Perm}(\alpha)$ with
$|\alpha| \ge 3$ and $\dim V \ge 1$, the ambient Cartesian space $\times^\alpha V$ admits no
$O$-basis. -/
theorem no_ambientHasOBasis_of_isMultiplyPretransitive [DecidableEq α] [Nonempty ι]
    (G : Subgroup (Equiv.Perm α)) [Fintype G] (hm : 3 ≤ Fintype.card α)
    (h2t : MulAction.IsMultiplyPretransitive G α 2)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] :
    ¬ AmbientHasOBasis G f := fun h ↦
  no_oBasis_stdPermChar_of_isMultiplyPretransitive G hm h2t f
    (h (stdPermChar G) (isIrreducibleCharacter_stdPermChar G hm h2t))

/-- **Corollary 2.5** (symmetric group specialization): for $m = |\alpha| \ge 3$ and $\dim V \ge 1$,
$\times^\alpha V$ admits no $O$-basis for $S_m$. -/
theorem no_ambientHasOBasis_top [DecidableEq α] [Nonempty ι]
    (G : Subgroup (Equiv.Perm α)) [Fintype G] (hG : G = ⊤) (hm : 3 ≤ Fintype.card α)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] :
    ¬ AmbientHasOBasis G f := by
  subst hG
  exact no_ambientHasOBasis_of_isMultiplyPretransitive ⊤ hm
    (MulAction.isMultiplyPretransitive_top_perm α 2) f

/-- **Corollary 2.5** (alternating group specialization): for $m = |\alpha| \ge 4$ and
$\dim V \ge 1$, $\times^\alpha V$ admits no $O$-basis for $A_m$. -/
theorem no_ambientHasOBasis_alternatingGroup [DecidableEq α] [Nonempty ι]
    (hm : 4 ≤ Fintype.card α)
    (f : OrthonormalBasis ι ℂ V) [FiniteDimensional ℂ V] :
    ¬ AmbientHasOBasis (alternatingGroup α) f := by
  have := alternatingGroup.isMultiplyPretransitive (α := α)
  have h2t : MulAction.IsMultiplyPretransitive (alternatingGroup α) α 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := Nat.card α - 2)
      (by rw [Nat.card_eq_fintype_card]; omega)
      (by omega : Nat.card α - 2 ≤ Nat.card α)
  exact no_ambientHasOBasis_of_isMultiplyPretransitive (alternatingGroup α) (by omega) h2t f

end TwoTransitive

end

end Papers.arxiv_2304_13990
