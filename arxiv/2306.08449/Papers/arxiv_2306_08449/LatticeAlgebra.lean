module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Giuseppe Ruzzi, Ezio
   Vasselli, "Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology",
   arXiv:2306.08449, https://arxiv.org/abs/2306.08449, DOI:
   https://doi.org/10.1007/s00220-023-04919-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2306_08449.Counterexamples

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinite-Dimensional Lattice Algebra, Duality, and Projection Equivalence

Constructs the Hilbert space `LatticeHilbert = ℓ²(EuclideanSpace ℝ (Fin 3) →₀ Fin 2, ℂ)`,
single-site elementary operators `siteOp x m n`, local von Neumann algebras `regionVN A`,
complement duality `(regionVN Aᶜ).commutant = regionVN A`, factoriality of the global ball net,
spatial translation covariance `latticeTranslRep`, and the von Neumann algebra projection
equivalence lemma `exists_isometry_range_eq_of_isometry_le`.

## Main declarations

* `LatticeSite`, `LatticeConfig`, `LatticeHilbert`, `basisVec`, `siteOp`
* `regionVN`, `regionVN_eq_commutant_compl`, `iSup_closedBall_regionVN_eq_top`
* `latticeTranslRep`, `latticeTranslRep_conj_mem_regionVN`
* `exists_isometry_range_eq_of_isometry_le`
-/

public section

namespace Papers.arxiv_2306_08449

open scoped ENNReal InnerProduct InnerProductSpace Papers.arxiv_2306_08449

/-! ### Lattice Hilbert space and single-site matrix units -/

/-- Spatial lattice sites in `ℝ³`. -/
abbrev LatticeSite : Type := EuclideanSpace ℝ (Fin 3)

/-- Finitely supported qubit configurations on `LatticeSite`. -/
abbrev LatticeConfig : Type := LatticeSite →₀ Fin 2

/-- Infinite-dimensional Hilbert space `ℓ²(LatticeConfig, ℂ)` carrying the lattice net. -/
abbrev LatticeHilbert : Type := lp (fun _ : LatticeConfig => ℂ) 2

/-- Canonical orthonormal basis vector `δ_f` in `LatticeHilbert`. -/
@[expose] noncomputable def basisVec (f : LatticeConfig) : LatticeHilbert :=
  lp.single 2 f (1 : ℂ)

@[simp]
theorem basisVec_apply (f g : LatticeConfig) :
    (basisVec f) g = if g = f then 1 else 0 := by
  classical
  simp [basisVec, lp.single_apply, Pi.single_apply, eq_comm]

theorem basisVec_ne_zero (f : LatticeConfig) : basisVec f ≠ 0 := by
  intro h
  have h0 := congrArg (fun ψ : LatticeHilbert => ψ f) h
  simp at h0

scoped instance instNontrivialLatticeHilbert : Nontrivial LatticeHilbert :=
  ⟨⟨basisVec 0, 0, basisVec_ne_zero 0⟩⟩

@[simp]
theorem inner_basisVec_left (f : LatticeConfig) (ψ : LatticeHilbert) :
    ⟪basisVec f, ψ⟫_ℂ = ψ f := by
  classical
  rw [basisVec, lp.inner_single_left]
  simp

@[simp]
theorem inner_basisVec_right (f : LatticeConfig) (ψ : LatticeHilbert) :
    ⟪ψ, basisVec f⟫_ℂ = star (ψ f) := by
  classical
  rw [basisVec, lp.inner_single_right]
  simp

theorem basisVec_norm (f : LatticeConfig) : ‖basisVec f‖ = 1 := by
  have h : ‖basisVec f‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_basisVec_left]
    simp
  nlinarith [norm_nonneg (basisVec f)]

theorem clm_ext_basisVec {A B : LatticeHilbert →L[ℂ] LatticeHilbert}
    (h : ∀ f : LatticeConfig, A (basisVec f) = B (basisVec f)) : A = B := by
  refine lp.ext_continuousLinearMap (ENNReal.ofNat_ne_top (n := nat_lit 2)) fun f => ?_
  refine ContinuousLinearMap.ext fun c => ?_
  have h1 : A (lp.singleContinuousLinearMap ℂ (fun _ : LatticeConfig => ℂ) 2 f c) =
      c • A (basisVec f) := by
    change A (lp.single 2 f c) = c • A (lp.single 2 f 1)
    rw [← map_smul]; congr 1; rw [← lp.single_smul, smul_eq_mul, mul_one]
  have h2 : B (lp.singleContinuousLinearMap ℂ (fun _ : LatticeConfig => ℂ) 2 f c) =
      c • B (basisVec f) := by
    change B (lp.single 2 f c) = c • B (lp.single 2 f 1)
    rw [← map_smul]; congr 1; rw [← lp.single_smul, smul_eq_mul, mul_one]
  exact h1.trans ((congrArg (c • ·) (h f)).trans h2.symm)

theorem clm_ext_inner_basisVec {A B : LatticeHilbert →L[ℂ] LatticeHilbert}
    (h : ∀ f₁ f₂ : LatticeConfig,
      ⟪basisVec f₁, A (basisVec f₂)⟫_ℂ = ⟪basisVec f₁, B (basisVec f₂)⟫_ℂ) : A = B := by
  refine clm_ext_basisVec fun f₂ => ?_
  refine lp.ext (funext fun f₁ => ?_)
  simpa only [inner_basisVec_left] using h f₁ f₂

theorem fins_sum_sq_le_norm_sq (ψ : LatticeHilbert) (s : Finset LatticeConfig) :
    ∑ f ∈ s, ‖ψ f‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖ψ‖ ^ (2 : ℝ≥0∞).toReal :=
  lp.sum_rpow_le_norm_rpow (by norm_num) ψ s

section SiteOperators

/-- Single-site elementary matrix unit `|m⟩⟨n|_x` acting at site `x : LatticeSite`. -/
@[expose] noncomputable def siteOp (x : LatticeSite) (m n : Fin 2) :
    LatticeHilbert →L[ℂ] LatticeHilbert :=
  let lin : LatticeHilbert →ₗ[ℂ] LatticeHilbert :=
    { toFun := fun ψ =>
        ⟨fun f => if f x = m then ψ (f.update x n) else 0, by
          refine memℓp_gen' (C := ‖ψ‖ ^ (2 : ℝ≥0∞).toReal) fun s => ?_
          classical
          let s' : Finset LatticeConfig := s.filter (fun f => f x = m)
          have hsum1 :
              ∑ f ∈ s, ‖if f x = m then ψ (f.update x n) else 0‖ ^ (2 : ℝ≥0∞).toReal =
                ∑ f ∈ s', ‖ψ (f.update x n)‖ ^ (2 : ℝ≥0∞).toReal := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun f _ => ?_
            split_ifs <;> simp
          have hinj : ∀ f₁ ∈ s', ∀ f₂ ∈ s', f₁.update x n = f₂.update x n → f₁ = f₂ := by
            intro f₁ hf₁ f₂ hf₂ heq
            refine Finsupp.ext fun y => ?_
            by_cases hy : y = x
            · subst hy
              exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
            · have h := DFunLike.congr_fun heq y
              simpa [Finsupp.update_apply, hy] using h
          rw [hsum1, ← Finset.sum_image (f := fun g => ‖ψ g‖ ^ (2 : ℝ≥0∞).toReal) hinj]
          exact lp.sum_rpow_le_norm_rpow (by norm_num) ψ (s'.image (fun f => f.update x n))⟩
      map_add' := fun ψ₁ ψ₂ => lp.ext (funext fun f => by
        change (if f x = m then (ψ₁ + ψ₂) (f.update x n) else 0) =
          (if f x = m then ψ₁ (f.update x n) else 0) +
            (if f x = m then ψ₂ (f.update x n) else 0)
        split_ifs <;> simp)
      map_smul' := fun c ψ => lp.ext (funext fun f => by
        change (if f x = m then (c • ψ) (f.update x n) else 0) =
          c * (if f x = m then ψ (f.update x n) else 0)
        split_ifs <;> simp) }
  lin.mkContinuous 1 fun ψ => by
    rw [one_mul]
    refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg ψ) fun s => ?_
    classical
    let s' : Finset LatticeConfig := s.filter (fun f => f x = m)
    have hsum1 :
        ∑ f ∈ s, ‖(lin ψ) f‖ ^ (2 : ℝ≥0∞).toReal =
          ∑ f ∈ s', ‖ψ (f.update x n)‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      change ‖if f x = m then ψ (f.update x n) else 0‖ ^ (2 : ℝ≥0∞).toReal = _
      split_ifs <;> simp
    have hinj : ∀ f₁ ∈ s', ∀ f₂ ∈ s', f₁.update x n = f₂.update x n → f₁ = f₂ := by
      intro f₁ hf₁ f₂ hf₂ heq
      refine Finsupp.ext fun y => ?_
      by_cases hy : y = x
      · subst hy
        exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
      · have h := DFunLike.congr_fun heq y
        simpa [Finsupp.update_apply, hy] using h
    rw [hsum1, ← Finset.sum_image (f := fun g => ‖ψ g‖ ^ (2 : ℝ≥0∞).toReal) hinj]
    exact lp.sum_rpow_le_norm_rpow (by norm_num) ψ (s'.image (fun f => f.update x n))

@[simp]
theorem siteOp_apply (x : LatticeSite) (m n : Fin 2) (ψ : LatticeHilbert) (f : LatticeConfig) :
    (siteOp x m n ψ) f = if f x = m then ψ (f.update x n) else 0 := rfl

@[simp]
theorem siteOp_basisVec (x : LatticeSite) (m n : Fin 2) (f : LatticeConfig) :
    siteOp x m n (basisVec f) = if f x = n then basisVec (f.update x m) else 0 := by
  refine lp.ext (funext fun g => ?_)
  simp only [siteOp_apply, basisVec_apply, apply_ite (fun v : LatticeHilbert => v g),
    lp.coeFn_zero, Pi.zero_apply]
  by_cases hgm : g x = m
  · by_cases hfn : f x = n
    · have heq : (g.update x n = f) ↔ (g = f.update x m) := by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · refine Finsupp.ext fun y => ?_
          by_cases hy : y = x
          · subst hy; simp [hgm, Finsupp.update_apply]
          · have hy' := DFunLike.congr_fun h y; simpa [Finsupp.update_apply, hy] using hy'
        · subst h
          refine Finsupp.ext fun y => ?_
          by_cases hy : y = x <;> simp [Finsupp.update_apply, hy, hfn]
      simp [hgm, hfn, heq]
    · have hne : g.update x n ≠ f := fun h => hfn (by
        have hx := DFunLike.congr_fun h x
        simpa [Finsupp.update_apply] using hx.symm)
      simp [hgm, hfn, hne]
  · by_cases hfn : f x = n
    · have hne : g ≠ f.update x m := fun h => hgm (by
        have hx := DFunLike.congr_fun h x
        simpa [Finsupp.update_apply] using hx)
      simp [hgm, hfn, hne]
    · simp [hgm, hfn]

@[simp]
theorem siteOp_star (x : LatticeSite) (m n : Fin 2) :
    star (siteOp x m n) = siteOp x n m := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine (ContinuousLinearMap.eq_adjoint_iff (siteOp x n m) (siteOp x m n)).mpr fun ψ₁ ψ₂ => ?_
  symm
  have hlhs : ⟪ψ₁, siteOp x m n ψ₂⟫_ℂ =
      ∑' g : LatticeConfig, star (ψ₁ g) * (if g x = m then ψ₂ (g.update x n) else 0) := by
    rw [lp.inner_eq_tsum]; congr 1; ext g; simp [RCLike.inner_apply, mul_comm]
  have hrhs : ⟪siteOp x n m ψ₁, ψ₂⟫_ℂ =
      ∑' f : LatticeConfig, star (if f x = n then ψ₁ (f.update x m) else 0) * ψ₂ f := by
    rw [lp.inner_eq_tsum]; congr 1; ext f; simp [RCLike.inner_apply, mul_comm]
  rw [hlhs, hrhs]
  let e : { f : LatticeConfig // f x = n } ≃ { g : LatticeConfig // g x = m } :=
    { toFun := fun f => ⟨f.1.update x m, by simp [Finsupp.update_apply]⟩
      invFun := fun g => ⟨g.1.update x n, by simp [Finsupp.update_apply]⟩
      left_inv := fun f => Subtype.ext (Finsupp.ext fun y => by
        by_cases hy : y = x
        · subst hy; simp [Finsupp.update_apply, f.2]
        · simp [Finsupp.update_apply, hy])
      right_inv := fun g => Subtype.ext (Finsupp.ext fun y => by
        by_cases hy : y = x
        · subst hy; simp [Finsupp.update_apply, g.2]
        · simp [Finsupp.update_apply, hy]) }
  have hR : (∑' f : LatticeConfig, star (if f x = n then ψ₁ (f.update x m) else 0) * ψ₂ f) =
      ∑' f : { f : LatticeConfig // f x = n }, star (ψ₁ (f.1.update x m)) * ψ₂ f.1 := by
    rw [← tsum_subtype_eq_of_support_subset (s := { f : LatticeConfig | f x = n })
      (fun f hf => by
        by_contra h
        have h' : f x ≠ n := h
        exact (Function.mem_support.mp hf) (by simp [h']))]
    exact tsum_congr fun f => by
      have hf : f.1 x = n := f.2
      simp [hf]
  have hL : (∑' g : LatticeConfig, star (ψ₁ g) * (if g x = m then ψ₂ (g.update x n) else 0)) =
      ∑' g : { g : LatticeConfig // g x = m }, star (ψ₁ g.1) * ψ₂ (g.1.update x n) := by
    rw [← tsum_subtype_eq_of_support_subset (s := { g : LatticeConfig | g x = m })
      (fun g hg => by
        by_contra h
        have h' : g x ≠ m := h
        exact (Function.mem_support.mp hg) (by simp [h']))]
    exact tsum_congr fun g => by
      have hg : g.1 x = m := g.2
      simp [hg]
  rw [hL, hR]
  refine (e.tsum_eq (fun g : { g : LatticeConfig // g x = m } =>
    star (ψ₁ g.1) * ψ₂ (g.1.update x n))).symm.trans (tsum_congr fun f => ?_)
  have hback : (f.1.update x m).update x n = f.1 := Finsupp.ext fun y => by
    by_cases hy : y = x
    · subst hy; simp [Finsupp.update_apply, f.2]
    · simp [Finsupp.update_apply, hy]
  simp [e, hback]

@[simp]
theorem siteOp_mul_self (x : LatticeSite) (m n n' k : Fin 2) :
    siteOp x m n * siteOp x n' k = if n = n' then siteOp x m k else 0 := by
  refine clm_ext_basisVec fun f => ?_
  change siteOp x m n (siteOp x n' k (basisVec f)) = _
  by_cases hfk : f x = k
  · by_cases hn : n = n'
    · subst hn; simp [hfk, Finsupp.update_apply]
    · simp [hfk, hn, Finsupp.update_apply, Ne.symm hn]
  · split_ifs <;> simp [hfk]

theorem siteOp_comm_of_ne {x y : LatticeSite} (hxy : x ≠ y) (m₁ n₁ m₂ n₂ : Fin 2) :
    siteOp x m₁ n₁ * siteOp y m₂ n₂ = siteOp y m₂ n₂ * siteOp x m₁ n₁ := by
  refine clm_ext_basisVec fun f => ?_
  change siteOp x m₁ n₁ (siteOp y m₂ n₂ (basisVec f)) =
    siteOp y m₂ n₂ (siteOp x m₁ n₁ (basisVec f))
  by_cases hf1 : f x = n₁ <;> by_cases hf2 : f y = n₂ <;>
    simp [hf1, hf2, Finsupp.update_apply, hxy, hxy.symm, f.update_comm hxy]

theorem siteOp_isStarProjection (x : LatticeSite) (m : Fin 2) :
    IsStarProjection (siteOp x m m) :=
  ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint]⟩

theorem siteOp_ne_zero (x : LatticeSite) (m : Fin 2) : siteOp x m m ≠ 0 := by
  intro h
  have h0 := congrArg (fun T : LatticeHilbert →L[ℂ] LatticeHilbert =>
    T (basisVec (Finsupp.single x m))) h
  simp only [zero_apply, siteOp_basisVec, Finsupp.single_eq_same, ↓reduceIte] at h0
  exact basisVec_ne_zero _ h0

theorem siteOp_zero_zero_ne_one (x : LatticeSite) : siteOp x 0 0 ≠ 1 := by
  intro h
  have h0 := congrArg (fun T : LatticeHilbert →L[ℂ] LatticeHilbert =>
    T (basisVec (Finsupp.single x 1))) h
  have hv : (Finsupp.single x (1 : Fin 2)) x = 1 := Finsupp.single_eq_same
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  simp only [one_apply_eq_self, siteOp_basisVec, hv, h01, ↓reduceIte] at h0
  exact (basisVec_ne_zero _).symm h0

end SiteOperators

/-! ### Local von Neumann algebras, factoriality, and relative Haag duality -/

section RegionAlgebras

/-- Generating set of single-site matrix units supported inside `A : Set LatticeSite`. -/
@[expose] def siteGenerators (A : Set LatticeSite) : Set (LatticeHilbert →L[ℂ] LatticeHilbert) :=
  { T | ∃ (x : LatticeSite) (m n : Fin 2), x ∈ A ∧ T = siteOp x m n }

/-- Local von Neumann algebra generated by all single-site operators in `A`. -/
@[expose] noncomputable def regionVN (A : Set LatticeSite) : VonNeumannAlgebra LatticeHilbert :=
  VonNeumannAlgebra.adjoin (siteGenerators A)

theorem regionVN_def (A : Set LatticeSite) :
    regionVN A = VonNeumannAlgebra.adjoin (siteGenerators A) := rfl

theorem siteOp_mem_regionVN {A : Set LatticeSite} {x : LatticeSite} (hx : x ∈ A) (m n : Fin 2) :
    siteOp x m n ∈ regionVN A :=
  VonNeumannAlgebra.subset_adjoin _ ⟨x, m, n, hx, rfl⟩

theorem regionVN_mono {A B : Set LatticeSite} (hAB : A ⊆ B) : regionVN A ≤ regionVN B := by
  refine VonNeumannAlgebra.adjoin_mono ?_
  rintro T ⟨x, m, n, hx, rfl⟩
  exact ⟨x, m, n, hAB hx, rfl⟩

theorem regionVN_iUnion {ι : Type*} (A : ι → Set LatticeSite) :
    regionVN (⋃ i, A i) = ⨆ i, regionVN (A i) := by
  have hgen : siteGenerators (⋃ i, A i) = ⋃ i, siteGenerators (A i) := by
    ext T
    simp only [siteGenerators, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨x, m, n, ⟨i, hx⟩, hT⟩ => ⟨i, x, m, n, hx, hT⟩,
      fun ⟨i, x, m, n, hx, hT⟩ => ⟨x, m, n, ⟨i, hx⟩, hT⟩⟩
  rw [regionVN_def, hgen, VonNeumannAlgebra.adjoin_iUnion]
  rfl

theorem regionVN_le_commutant {A B : Set LatticeSite} (hAB : Disjoint A B) :
    regionVN A ≤ (regionVN B).commutant := by
  dsimp only [regionVN]
  rw [VonNeumannAlgebra.adjoin_le_iff]
  rintro _ ⟨x, m₁, n₁, hx, rfl⟩
  rw [VonNeumannAlgebra.coe_commutant_adjoin]
  intro T hT
  rcases hT with ⟨y, m₂, n₂, hy, hT⟩ | ⟨y, m₂, n₂, hy, hT⟩
  · have hyx : y ≠ x := fun h => Set.disjoint_left.mp hAB hx (h ▸ hy)
    subst hT
    exact siteOp_comm_of_ne hyx m₂ n₂ m₁ n₁
  · have hyx : y ≠ x := fun h => Set.disjoint_left.mp hAB hx (h ▸ hy)
    have hT' : T = siteOp y n₂ m₂ := by rw [← star_star T, hT, siteOp_star]
    subst hT'
    exact siteOp_comm_of_ne hyx n₂ m₂ m₁ n₁

theorem mem_commutant_regionVN_iff {A : Set LatticeSite}
    {T : LatticeHilbert →L[ℂ] LatticeHilbert} :
    T ∈ (regionVN A).commutant ↔
      ∀ (x : LatticeSite) (m n : Fin 2), x ∈ A → siteOp x m n * T = T * siteOp x m n := by
  dsimp only [regionVN]
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin]
  refine ⟨fun h x m n hx => h (siteOp x m n) (Or.inl ⟨x, m, n, hx, rfl⟩), fun h S hS => ?_⟩
  rcases hS with ⟨x, m, n, hx, hS⟩ | ⟨x, m, n, hx, hS⟩
  · subst hS; exact h x m n hx
  · have hS' : S = siteOp x n m := by rw [← star_star S, hS, siteOp_star]
    subst hS'; exact h x n m hx

private lemma commutant_inner_eq_zero_of_site_ne {A : Set LatticeSite}
    {T : LatticeHilbert →L[ℂ] LatticeHilbert} (hT : T ∈ (regionVN A).commutant)
    {f₁ f₂ : LatticeConfig} {x : LatticeSite} (hx : x ∈ A) (hfx : f₁ x ≠ f₂ x) :
    ⟪basisVec f₁, T (basisVec f₂)⟫_ℂ = 0 := by
  have hcomm := (mem_commutant_regionVN_iff.mp hT) x (f₁ x) (f₁ x) hx
  have h1 : siteOp x (f₁ x) (f₁ x) (basisVec f₁) = basisVec f₁ := by
    simp [Finsupp.update_self]
  have h2 : siteOp x (f₁ x) (f₁ x) (basisVec f₂) = 0 := by
    simp [hfx.symm]
  have hadj : (siteOp x (f₁ x) (f₁ x))† = siteOp x (f₁ x) (f₁ x) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, siteOp_star]
  calc ⟪basisVec f₁, T (basisVec f₂)⟫_ℂ
    _ = ⟪siteOp x (f₁ x) (f₁ x) (basisVec f₁), T (basisVec f₂)⟫_ℂ := by rw [h1]
    _ = ⟪basisVec f₁, (siteOp x (f₁ x) (f₁ x) * T) (basisVec f₂)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj]; rfl
    _ = ⟪basisVec f₁, T (siteOp x (f₁ x) (f₁ x) (basisVec f₂))⟫_ℂ := by
      rw [hcomm]; rfl
    _ = 0 := by rw [h2, map_zero, inner_zero_right]

private lemma commutant_inner_update_site {A : Set LatticeSite}
    {T : LatticeHilbert →L[ℂ] LatticeHilbert} (hT : T ∈ (regionVN A).commutant)
    {g₁ g₂ : LatticeConfig} {x : LatticeSite} (hx : x ∈ A) (hg : g₁ x = g₂ x) (n : Fin 2) :
    ⟪basisVec (g₁.update x n), T (basisVec (g₂.update x n))⟫_ℂ =
      ⟪basisVec g₁, T (basisVec g₂)⟫_ℂ := by
  let m : Fin 2 := g₁ x
  have hm₂ : g₂ x = m := hg.symm
  have hcomm := (mem_commutant_regionVN_iff.mp hT) x n m hx
  have h1 : siteOp x n m (basisVec g₁) = basisVec (g₁.update x n) := by simp [m]
  have h2 : siteOp x n m (basisVec g₂) = basisVec (g₂.update x n) := by simp [hm₂]
  have hadj : (siteOp x n m)† = siteOp x m n := by
    rw [← ContinuousLinearMap.star_eq_adjoint, siteOp_star]
  have hprod : siteOp x m n (siteOp x n m (T (basisVec g₂))) =
      siteOp x m m (T (basisVec g₂)) := by
    change (siteOp x m n * siteOp x n m) (T (basisVec g₂)) = _
    simp
  have hadj_mm : (siteOp x m m)† = siteOp x m m := by
    rw [← ContinuousLinearMap.star_eq_adjoint, siteOp_star]
  calc ⟪basisVec (g₁.update x n), T (basisVec (g₂.update x n))⟫_ℂ
    _ = ⟪siteOp x n m (basisVec g₁), (T * siteOp x n m) (basisVec g₂)⟫_ℂ := by
      rw [h1]; change _ = ⟪_, T (siteOp x n m (basisVec g₂))⟫_ℂ; rw [h2]
    _ = ⟪siteOp x n m (basisVec g₁), (siteOp x n m * T) (basisVec g₂)⟫_ℂ := by rw [hcomm]
    _ = ⟪basisVec g₁, siteOp x m n (siteOp x n m (T (basisVec g₂)))⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj]; rfl
    _ = ⟪basisVec g₁, (siteOp x m m * T) (basisVec g₂)⟫_ℂ := by rw [hprod]; rfl
    _ = ⟪siteOp x m m (basisVec g₁), T (basisVec g₂)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj_mm]; rfl
    _ = ⟪basisVec g₁, T (basisVec g₂)⟫_ℂ := by simp [m, Finsupp.update_self]

private lemma commutant_inner_finset_ind {A : Set LatticeSite}
    {T : LatticeHilbert →L[ℂ] LatticeHilbert} (hT : T ∈ (regionVN A).commutant)
    (h₁ h₂ : LatticeConfig) (hh : ∀ x ∈ A, h₁ x = h₂ x) :
    ∀ (s : Finset LatticeSite) (g₁ g₂ : LatticeConfig),
      (∀ x ∉ A, g₁ x = h₁ x ∧ g₂ x = h₂ x) →
      (∀ x ∈ A, x ∉ s → g₁ x = h₁ x ∧ g₂ x = h₂ x) →
      (∀ x ∈ A, g₁ x = g₂ x) →
      ⟪basisVec g₁, T (basisVec g₂)⟫_ℂ = ⟪basisVec h₁, T (basisVec h₂)⟫_ℂ := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g₁ g₂ hout hrest _
    have hg₁ : g₁ = h₁ := Finsupp.ext fun x => by
      by_cases hx : x ∈ A
      · exact (hrest x hx (Finset.notMem_empty x)).1
      · exact (hout x hx).1
    have hg₂ : g₂ = h₂ := Finsupp.ext fun x => by
      by_cases hx : x ∈ A
      · exact (hrest x hx (Finset.notMem_empty x)).2
      · exact (hout x hx).2
    rw [hg₁, hg₂]
  | @insert x s hxs ih =>
    intro g₁ g₂ hout hrest hagree
    by_cases hx : x ∈ A
    · have hstep := commutant_inner_update_site hT hx (hagree x hx) (h₁ x)
      rw [← hstep]
      refine ih (g₁.update x (h₁ x)) (g₂.update x (h₁ x)) ?_ ?_ ?_
      · intro y hy
        have hyx : y ≠ x := fun heq => hy (heq ▸ hx)
        simpa [Finsupp.update_apply, hyx] using hout y hy
      · intro y hy hyns
        by_cases hyx : y = x
        · subst hyx
          exact ⟨by simp [Finsupp.update_apply], by simp [Finsupp.update_apply, hh y hy]⟩
        · have hy2 : y ∉ insert x s :=
            fun h => hyns (Finset.mem_insert.mp h |>.resolve_left hyx)
          simpa [Finsupp.update_apply, hyx] using hrest y hy hy2
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [Finsupp.update_apply]
        · simpa [Finsupp.update_apply, hyx] using hagree y hy
    · refine ih g₁ g₂ hout ?_ hagree
      intro y hy hyns
      have hyx : y ≠ x := fun heq => hx (heq ▸ hy)
      exact hrest y hy (fun h => hyns (Finset.mem_insert.mp h |>.resolve_left hyx))

private lemma commutant_inner_eq_of_filter {A : Set LatticeSite}
    {T : LatticeHilbert →L[ℂ] LatticeHilbert} (hT : T ∈ (regionVN A).commutant)
    {f₁ f₂ h₁ h₂ : LatticeConfig}
    (hout : ∀ x ∉ A, f₁ x = h₁ x ∧ f₂ x = h₂ x)
    (hin₁ : ∀ x ∈ A, f₁ x = f₂ x) (hin₂ : ∀ x ∈ A, h₁ x = h₂ x) :
    ⟪basisVec f₁, T (basisVec f₂)⟫_ℂ = ⟪basisVec h₁, T (basisVec h₂)⟫_ℂ := by
  let s : Finset LatticeSite := f₁.support ∪ f₂.support ∪ h₁.support ∪ h₂.support
  refine commutant_inner_finset_ind hT h₁ h₂ hin₂ s f₁ f₂ hout (fun x _ hxs => ?_) hin₁
  have h1 : x ∉ f₁.support := fun h => hxs (by simp [s, h])
  have h2 : x ∉ f₂.support := fun h => hxs (by simp [s, h])
  have h3 : x ∉ h₁.support := fun h => hxs (by simp [s, h])
  have h4 : x ∉ h₂.support := fun h => hxs (by simp [s, h])
  simp only [Finsupp.notMem_support_iff] at h1 h2 h3 h4
  exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩

/-- Duality inside `B(LatticeHilbert)`: `(regionVN Aᶜ).commutant = regionVN A`. -/
theorem regionVN_eq_commutant_compl (A : Set LatticeSite) :
    regionVN A = (regionVN Aᶜ).commutant := by
  refine le_antisymm (regionVN_le_commutant disjoint_compl_right) ?_
  rw [← (regionVN A).commutant_commutant]
  intro M hM
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro N hN
  refine clm_ext_inner_basisVec fun f₁ f₂ => ?_
  classical
  let g₀ : LatticeConfig := f₂.filter (· ∈ A) + f₁.filter (· ∉ A)
  let g₁ : LatticeConfig := f₁.filter (· ∈ A) + f₂.filter (· ∉ A)
  have hMstar : star M ∈ (regionVN Aᶜ).commutant := star_mem hM
  have hNstar : star N ∈ (regionVN A).commutant := star_mem hN
  have hsum_MN : ⟪basisVec f₁, (M * N) (basisVec f₂)⟫_ℂ =
      ⟪basisVec f₁, M (basisVec g₀)⟫_ℂ * ⟪basisVec g₀, N (basisVec f₂)⟫_ℂ := by
    change ⟪basisVec f₁, M (N (basisVec f₂))⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      lp.inner_eq_tsum]
    have hsingle : ∀ g : LatticeConfig, g ≠ g₀ →
        ⟪(star M (basisVec f₁)) g, (N (basisVec f₂)) g⟫_ℂ = 0 := by
      intro g hne
      by_cases h_out : ∀ x ∉ A, g x = f₁ x
      · have h_in : ¬ ∀ x ∈ A, g x = f₂ x := by
          intro hin; apply hne; refine Finsupp.ext fun x => ?_
          by_cases hx : x ∈ A <;> simp [g₀, Finsupp.add_apply, hx, h_out, hin]
        push Not at h_in
        obtain ⟨x, hxA, hgx⟩ := h_in
        have hNz := commutant_inner_eq_zero_of_site_ne hN hxA hgx
        rw [inner_basisVec_left] at hNz
        simp [hNz]
      · push Not at h_out
        obtain ⟨x, hxAc, hgx⟩ := h_out
        have hMz := commutant_inner_eq_zero_of_site_ne hMstar hxAc hgx
        rw [inner_basisVec_left] at hMz
        simp [hMz]
    rw [tsum_eq_single g₀ hsingle]
    have hL : starRingEnd ℂ ((star M (basisVec f₁)) g₀) = ⟪basisVec f₁, M (basisVec g₀)⟫_ℂ := by
      rw [← inner_basisVec_left g₀ (star M (basisVec f₁)), inner_conj_symm]
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have hR : (N (basisVec f₂)) g₀ = ⟪basisVec g₀, N (basisVec f₂)⟫_ℂ :=
      (inner_basisVec_left g₀ (N (basisVec f₂))).symm
    rw [RCLike.inner_apply, mul_comm, hL, hR]
  have hsum_NM : ⟪basisVec f₁, (N * M) (basisVec f₂)⟫_ℂ =
      ⟪basisVec f₁, N (basisVec g₁)⟫_ℂ * ⟪basisVec g₁, M (basisVec f₂)⟫_ℂ := by
    change ⟪basisVec f₁, N (M (basisVec f₂))⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      lp.inner_eq_tsum]
    have hsingle : ∀ g : LatticeConfig, g ≠ g₁ →
        ⟪(star N (basisVec f₁)) g, (M (basisVec f₂)) g⟫_ℂ = 0 := by
      intro g hne
      by_cases h_in : ∀ x ∈ A, g x = f₁ x
      · have h_out : ¬ ∀ x ∉ A, g x = f₂ x := by
          intro hout; apply hne; refine Finsupp.ext fun x => ?_
          by_cases hx : x ∈ A <;> simp [g₁, Finsupp.add_apply, hx, h_in, hout]
        push Not at h_out
        obtain ⟨x, hxAc, hgx⟩ := h_out
        have hMz := commutant_inner_eq_zero_of_site_ne hM hxAc hgx
        rw [inner_basisVec_left] at hMz
        simp [hMz]
      · push Not at h_in
        obtain ⟨x, hxA, hgx⟩ := h_in
        have hNz := commutant_inner_eq_zero_of_site_ne hNstar hxA hgx
        rw [inner_basisVec_left] at hNz
        simp [hNz]
    rw [tsum_eq_single g₁ hsingle]
    have hL : starRingEnd ℂ ((star N (basisVec f₁)) g₁) = ⟪basisVec f₁, N (basisVec g₁)⟫_ℂ := by
      rw [← inner_basisVec_left g₁ (star N (basisVec f₁)), inner_conj_symm]
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have hR : (M (basisVec f₂)) g₁ = ⟪basisVec g₁, M (basisVec f₂)⟫_ℂ :=
      (inner_basisVec_left g₁ (M (basisVec f₂))).symm
    rw [RCLike.inner_apply, mul_comm, hL, hR]
  have hM_eq : ⟪basisVec f₁, M (basisVec g₀)⟫_ℂ = ⟪basisVec g₁, M (basisVec f₂)⟫_ℂ := by
    refine commutant_inner_eq_of_filter (A := Aᶜ) hM ?_ ?_ ?_
    · intro x hx
      have hxA : x ∈ A := by simpa using hx
      simp [g₀, g₁, Finsupp.add_apply, hxA]
    · intro x hx
      have hxA : x ∉ A := hx
      simp [g₀, Finsupp.add_apply, hxA]
    · intro x hx
      have hxA : x ∉ A := hx
      simp [g₁, Finsupp.add_apply, hxA]
  have hN_eq : ⟪basisVec g₀, N (basisVec f₂)⟫_ℂ = ⟪basisVec f₁, N (basisVec g₁)⟫_ℂ := by
    refine commutant_inner_eq_of_filter (A := A) hN ?_ ?_ ?_
    · intro x hxA
      simp [g₀, g₁, Finsupp.add_apply, hxA]
    · intro x hxA
      simp [g₀, Finsupp.add_apply, hxA]
    · intro x hxA
      simp [g₁, Finsupp.add_apply, hxA]
  rw [hsum_MN, hsum_NM, hM_eq, hN_eq, mul_comm]

theorem iSup_closedBall_regionVN_eq_top :
    (⨆ o : OpenBall3, regionVN (Metric.closedBall o.center o.radius)) = ⊤ := by
  rw [← VonNeumannAlgebra.commutant_eq_bot_iff, VonNeumannAlgebra.commutant_iSup, eq_bot_iff]
  intro τ hτ
  rw [VonNeumannAlgebra.mem_iInf] at hτ
  have hcomm_all : τ ∈ (regionVN Set.univ).commutant := by
    rw [mem_commutant_regionVN_iff]
    intro x m n _
    let o : OpenBall3 := ⟨x, 1, zero_lt_one⟩
    have hx : x ∈ Metric.closedBall o.center o.radius := by simp [o]
    exact (mem_commutant_regionVN_iff.mp (hτ o)) x m n hx
  let c : ℂ := ⟪basisVec 0, τ (basisVec 0)⟫_ℂ
  have hτ_eq : τ = c • (1 : LatticeHilbert →L[ℂ] LatticeHilbert) := by
    refine clm_ext_inner_basisVec fun f₁ f₂ => ?_
    by_cases h12 : f₁ = f₂
    · subst h12
      simp only [smul_apply, one_apply_eq_self, inner_smul_right,
        inner_basisVec_left, basisVec_apply, ↓reduceIte, mul_one]
      rw [← inner_basisVec_left f₁ (τ (basisVec f₁))]
      exact commutant_inner_eq_of_filter (A := Set.univ) hcomm_all
        (fun x hx => absurd (Set.mem_univ x) hx) (fun _ _ => rfl) (fun _ _ => rfl)
    · have hex : ∃ x : LatticeSite, f₁ x ≠ f₂ x := by
        by_contra hall; push Not at hall; exact h12 (Finsupp.ext hall)
      obtain ⟨x, hfx⟩ := hex
      have h0 := commutant_inner_eq_zero_of_site_ne hcomm_all (Set.mem_univ x) hfx
      simp only [h0, smul_apply, one_apply_eq_self, inner_smul_right, inner_basisVec_left,
        basisVec_apply, h12, ↓reduceIte, mul_zero]
  rw [hτ_eq, VonNeumannAlgebra.mem_bot, ← Algebra.algebraMap_eq_smul_one]
  exact Set.mem_range_self c

theorem closedBall_compl_eq_iUnion_perp (o : OpenBall3) :
    (Metric.closedBall o.center o.radius)ᶜ =
      ⋃ a : { a : OpenBall3 // CausalPoset.perp a o },
        Metric.closedBall a.1.center a.1.radius := by
  ext x
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le, Set.mem_iUnion, Subtype.exists]
  refine ⟨fun hx => ?_, fun ⟨a, hao, hxa⟩ => ?_⟩
  · let r : ℝ := (dist x o.center - o.radius) / 2
    have hr : 0 < r := by dsimp [r]; linarith
    refine ⟨⟨x, r, hr⟩, ?_, ?_⟩
    · change OpenBall3.perp ⟨x, r, hr⟩ o
      rw [OpenBall3.perp_iff]; dsimp [r]; linarith
    · simp [hr.le]
  · change OpenBall3.perp a o at hao
    rw [OpenBall3.perp_iff] at hao
    have htri : dist a.center o.center ≤ dist a.center x + dist x o.center :=
      dist_triangle a.center x o.center
    rw [dist_comm a.center x] at htri
    linarith

end RegionAlgebras

/-! ### Translation covariance on the lattice Hilbert space -/

section LatticeTranslation

/-- Bijection on `LatticeConfig` induced by spatial translation by `g`. -/
@[expose] noncomputable def configTranslateEquiv
    (g : Multiplicative (EuclideanSpace ℝ (Fin 3))) : LatticeConfig ≃ LatticeConfig :=
  Finsupp.equivCongrLeft (Equiv.addLeft (Multiplicative.toAdd g))

@[simp]
theorem configTranslateEquiv_apply (g : Multiplicative (EuclideanSpace ℝ (Fin 3)))
    (f : LatticeConfig) (x : LatticeSite) :
    configTranslateEquiv g f x = f (x - Multiplicative.toAdd g) := by
  change Finsupp.equivMapDomain (Equiv.addLeft (Multiplicative.toAdd g)) f x = _
  rw [Finsupp.equivMapDomain_apply]
  change f (-Multiplicative.toAdd g + x) = _
  rw [neg_add_eq_sub]

theorem configTranslateEquiv_one :
    configTranslateEquiv (1 : Multiplicative (EuclideanSpace ℝ (Fin 3))) = Equiv.refl _ := by
  refine Equiv.ext fun f => Finsupp.ext fun x => ?_
  simp

theorem configTranslateEquiv_mul
    (g₁ g₂ : Multiplicative (EuclideanSpace ℝ (Fin 3))) (f : LatticeConfig) :
    configTranslateEquiv (g₁ * g₂) f = configTranslateEquiv g₁ (configTranslateEquiv g₂ f) := by
  refine Finsupp.ext fun x => ?_
  simp only [configTranslateEquiv_apply, toAdd_mul, sub_add_eq_sub_sub]

/-- Linear isometry equivalence on `LatticeHilbert` permuting basis configurations by `e`. -/
@[expose] noncomputable def permuteHilbertLIE (e : LatticeConfig ≃ LatticeConfig) :
    LatticeHilbert ≃ₗᵢ[ℂ] LatticeHilbert where
  toFun ψ :=
    ⟨fun f => ψ (e.symm f), by
      refine memℓp_gen' (C := ‖ψ‖ ^ (2 : ℝ≥0∞).toReal) fun s => ?_
      have hinj : ∀ f₁ ∈ s, ∀ f₂ ∈ s, e.symm f₁ = e.symm f₂ → f₁ = f₂ :=
        fun _ _ _ _ h => e.symm.injective h
      rw [← Finset.sum_image (f := fun g => ‖ψ g‖ ^ (2 : ℝ≥0∞).toReal) hinj]
      exact lp.sum_rpow_le_norm_rpow (by norm_num) ψ (s.image e.symm)⟩
  invFun ψ :=
    ⟨fun f => ψ (e f), by
      refine memℓp_gen' (C := ‖ψ‖ ^ (2 : ℝ≥0∞).toReal) fun s => ?_
      have hinj : ∀ f₁ ∈ s, ∀ f₂ ∈ s, e f₁ = e f₂ → f₁ = f₂ :=
        fun _ _ _ _ h => e.injective h
      rw [← Finset.sum_image (f := fun g => ‖ψ g‖ ^ (2 : ℝ≥0∞).toReal) hinj]
      exact lp.sum_rpow_le_norm_rpow (by norm_num) ψ (s.image e)⟩
  left_inv ψ := lp.ext (funext fun f => by simp)
  right_inv ψ := lp.ext (funext fun f => by simp)
  map_add' ψ₁ ψ₂ := lp.ext (funext fun f => rfl)
  map_smul' c ψ := lp.ext (funext fun f => rfl)
  norm_map' ψ := by
    have hp : (2 : ℝ≥0∞).toReal ≠ 0 := by norm_num
    let φ : LatticeHilbert :=
      ⟨fun f => ψ (e.symm f), by
        refine memℓp_gen' (C := ‖ψ‖ ^ (2 : ℝ≥0∞).toReal) fun s => ?_
        have hinj : ∀ f₁ ∈ s, ∀ f₂ ∈ s, e.symm f₁ = e.symm f₂ → f₁ = f₂ :=
          fun _ _ _ _ h => e.symm.injective h
        rw [← Finset.sum_image (f := fun g => ‖ψ g‖ ^ (2 : ℝ≥0∞).toReal) hinj]
        exact lp.sum_rpow_le_norm_rpow (by norm_num) ψ (s.image e.symm)⟩
    have h1 : ‖φ‖ ^ (2 : ℝ≥0∞).toReal = ∑' i, ‖ψ (e.symm i)‖ ^ (2 : ℝ≥0∞).toReal :=
      lp.norm_rpow_eq_tsum (by norm_num) φ
    have h2 : ‖ψ‖ ^ (2 : ℝ≥0∞).toReal = ∑' g, ‖ψ g‖ ^ (2 : ℝ≥0∞).toReal :=
      lp.norm_rpow_eq_tsum (by norm_num) ψ
    have h : ‖φ‖ ^ (2 : ℝ≥0∞).toReal = ‖ψ‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [h1, h2]
      exact e.symm.tsum_eq (fun g => ‖ψ g‖ ^ (2 : ℝ≥0∞).toReal)
    exact Real.rpow_left_injOn hp (norm_nonneg φ) (norm_nonneg ψ) h

@[simp]
theorem permuteHilbertLIE_basisVec (e : LatticeConfig ≃ LatticeConfig) (f : LatticeConfig) :
    permuteHilbertLIE e (basisVec f) = basisVec (e f) := by
  refine lp.ext (funext fun g => ?_)
  change (basisVec f) (e.symm g) = (basisVec (e f)) g
  simp [basisVec_apply, e.symm_apply_eq]

/-- Unitary spatial-translation representation on `LatticeHilbert`. -/
@[expose] noncomputable def latticeTranslRep :
    Multiplicative (EuclideanSpace ℝ (Fin 3)) →* unitary (LatticeHilbert →L[ℂ] LatticeHilbert) where
  toFun g := Unitary.linearIsometryEquiv.symm (permuteHilbertLIE (configTranslateEquiv g))
  map_one' := by
    apply Unitary.linearIsometryEquiv.injective
    rw [MulEquiv.apply_symm_apply, map_one]
    refine LinearIsometryEquiv.ext fun ψ => lp.ext (funext fun f => ?_)
    change ψ ((configTranslateEquiv 1).symm f) = ψ f
    simp [configTranslateEquiv_one]
  map_mul' g₁ g₂ := by
    apply Unitary.linearIsometryEquiv.injective
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
    refine LinearIsometryEquiv.ext fun ψ => lp.ext (funext fun f => ?_)
    change ψ ((configTranslateEquiv (g₁ * g₂)).symm f) =
      ψ ((configTranslateEquiv g₂).symm ((configTranslateEquiv g₁).symm f))
    refine congrArg (fun k => ψ k) ?_
    rw [Equiv.symm_apply_eq, configTranslateEquiv_mul, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

@[simp]
theorem latticeTranslRep_basisVec (g : Multiplicative (EuclideanSpace ℝ (Fin 3)))
    (f : LatticeConfig) :
    (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) (basisVec f) =
      basisVec (configTranslateEquiv g f) := by
  change (permuteHilbertLIE (configTranslateEquiv g)) (basisVec f) = _
  exact permuteHilbertLIE_basisVec (configTranslateEquiv g) f

theorem latticeTranslRep_conj_siteOp (g : Multiplicative (EuclideanSpace ℝ (Fin 3)))
    (x : LatticeSite) (m n : Fin 2) :
    (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) * siteOp x m n *
        star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) =
      siteOp (Multiplicative.toAdd g + x) m n := by
  have hstar_apply : ∀ f : LatticeConfig,
      (star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert))
        (basisVec (configTranslateEquiv g f)) = basisVec f := by
    intro f
    have hmul := Unitary.coe_star_mul_self (latticeTranslRep g)
    have h1 := congrArg (fun T : LatticeHilbert →L[ℂ] LatticeHilbert => T (basisVec f)) hmul
    change (star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert))
      ((latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) (basisVec f)) = basisVec f at h1
    simpa [latticeTranslRep_basisVec] using h1
  refine clm_ext_basisVec fun f' => ?_
  let f : LatticeConfig := (configTranslateEquiv g).symm f'
  have hf' : configTranslateEquiv g f = f' := (configTranslateEquiv g).apply_symm_apply f'
  rw [← hf']
  change (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert)
    (siteOp x m n ((star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert))
      (basisVec (configTranslateEquiv g f)))) = _
  rw [hstar_apply f, siteOp_basisVec]
  have hx_eq : (configTranslateEquiv g f) (Multiplicative.toAdd g + x) = f x := by simp
  have hupd_eq : configTranslateEquiv g (f.update x m) =
      (configTranslateEquiv g f).update (Multiplicative.toAdd g + x) m := by
    refine Finsupp.ext fun y => ?_
    by_cases hy : y = Multiplicative.toAdd g + x
    · subst hy; simp [Finsupp.update_apply]
    · have hy' : y - Multiplicative.toAdd g ≠ x := fun heq => hy (by rw [← heq, add_sub_cancel])
      simp [Finsupp.update_apply, hy, hy']
  by_cases hfx : f x = n
  · simp [hfx, hx_eq, hupd_eq]
  · simp [hfx, hx_eq]

private lemma conj_mem_adjoin_of_subset {u : LatticeHilbert →L[ℂ] LatticeHilbert}
    (hu : u ∈ unitary (LatticeHilbert →L[ℂ] LatticeHilbert))
    {s t : Set (LatticeHilbert →L[ℂ] LatticeHilbert)}
    (hst : ∀ a ∈ s, u * a * star u ∈ VonNeumannAlgebra.adjoin t)
    {x : LatticeHilbert →L[ℂ] LatticeHilbert} (hx : x ∈ VonNeumannAlgebra.adjoin s) :
    u * x * star u ∈ VonNeumannAlgebra.adjoin t := by
  have hu1 : star u * u = 1 := Unitary.coe_star_mul_self ⟨u, hu⟩
  have hu2 : u * star u = 1 := Unitary.coe_mul_star_self ⟨u, hu⟩
  rw [← (VonNeumannAlgebra.adjoin t).commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro z hz
  have hz_conj : star u * z * u ∈ (VonNeumannAlgebra.adjoin s).commutant := by
    rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin]
    intro a ha
    have hconj : u * a * star u ∈ VonNeumannAlgebra.adjoin t := by
      rcases ha with ha | ha
      · exact hst a ha
      · have h1 : star (u * star a * star u) ∈ VonNeumannAlgebra.adjoin t :=
          star_mem (hst (star a) ha)
        simpa [star_mul, star_star, mul_assoc] using h1
    have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hz (u * a * star u) hconj
    calc a * (star u * z * u)
      _ = star u * ((u * a * star u) * z) * u := by
        simp only [mul_assoc, ← mul_assoc (star u) u, hu1, one_mul]
      _ = star u * (z * (u * a * star u)) * u := by rw [hcomm]
      _ = (star u * z * u) * a := by
        simp only [mul_assoc, hu1, mul_one]
  have hcomm_x := VonNeumannAlgebra.mem_commutant_iff.mp hz_conj x hx
  calc z * (u * x * star u)
    _ = u * ((star u * z * u) * x) * star u := by
      simp only [mul_assoc]
      calc z * (u * (x * star u))
        _ = (u * star u) * z * (u * (x * star u)) := by rw [hu2, one_mul]
        _ = u * (star u * z * u * x) * star u := by simp only [mul_assoc]
    _ = u * (x * (star u * z * u)) * star u := by rw [hcomm_x]
    _ = (u * x * star u) * z := by
      simp only [mul_assoc]
      calc u * (x * (star u * (z * (u * star u))))
        _ = u * (x * (star u * (z * 1))) := by rw [hu2]
        _ = u * (x * (star u * z)) := by rw [mul_one]

theorem latticeTranslRep_conj_mem_regionVN (g : Multiplicative (EuclideanSpace ℝ (Fin 3)))
    (A : Set LatticeSite) {T : LatticeHilbert →L[ℂ] LatticeHilbert} :
    ((latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) * T *
        star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert)) ∈
      regionVN ((fun x => Multiplicative.toAdd g + x) '' A) ↔ T ∈ regionVN A := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hinv : (star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) *
        ((latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) * T *
          star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert)) *
        star (star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert))) = T := by
      rw [star_star]
      calc _ = (star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) *
            (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert)) * T *
            (star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) *
              (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert)) := by
            simp only [mul_assoc]
        _ = T := by simp
    rw [← hinv]
    dsimp only [regionVN] at h ⊢
    refine conj_mem_adjoin_of_subset (star (latticeTranslRep g)).2 ?_ h
    rintro _ ⟨y, m, n, ⟨x, hx, rfl⟩, rfl⟩
    dsimp only
    have hconj : star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) *
        siteOp (Multiplicative.toAdd g + x) m n *
        star (star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert)) =
        siteOp x m n := by
      rw [star_star, ← latticeTranslRep_conj_siteOp g x m n]
      calc _ = (star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) *
            (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert)) * siteOp x m n *
            (star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) *
              (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert)) := by
            simp only [mul_assoc]
        _ = siteOp x m n := by simp
    change star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert) *
        siteOp (Multiplicative.toAdd g + x) m n *
        star (star (latticeTranslRep g : LatticeHilbert →L[ℂ] LatticeHilbert)) ∈ _
    rw [hconj]
    exact VonNeumannAlgebra.subset_adjoin _ ⟨x, m, n, hx, rfl⟩
  · dsimp only [regionVN] at h ⊢
    refine conj_mem_adjoin_of_subset (latticeTranslRep g).2 ?_ h
    rintro _ ⟨x, m, n, hx, rfl⟩
    rw [latticeTranslRep_conj_siteOp]
    exact VonNeumannAlgebra.subset_adjoin _ ⟨Multiplicative.toAdd g + x, m, n, ⟨x, hx, rfl⟩, rfl⟩

theorem closedBall_translate_eq (g : Multiplicative (EuclideanSpace ℝ (Fin 3))) (o : OpenBall3) :
    Metric.closedBall (g • o).center (g • o).radius =
      (fun x => Multiplicative.toAdd g + x) '' Metric.closedBall o.center o.radius := by
  ext y
  simp only [OpenBall3.smul_center, OpenBall3.smul_radius, Metric.mem_closedBall, Set.mem_image]
  refine ⟨fun h => ⟨y - Multiplicative.toAdd g, ?_, add_sub_cancel _ _⟩, ?_⟩
  · rw [dist_eq_norm] at h ⊢
    rwa [sub_add_eq_sub_sub] at h
  · rintro ⟨x, hx, rfl⟩
    simpa [dist_eq_norm, add_comm] using hx

end LatticeTranslation

/-! ### Projection equivalence inside von Neumann algebras -/

section ProjectionEquivalence

private lemma invtSubmodule_iSup {ι : Type*} (U : ι → Submodule ℂ LatticeHilbert)
    (A : Module.End ℂ LatticeHilbert) (hU : ∀ i, U i ∈ A.invtSubmodule) :
    (⨆ i, U i) ∈ A.invtSubmodule := by
  change (⨆ i, U i) ≤ (⨆ i, U i).comap A
  exact iSup_le fun i x hx => le_iSup U i (hU i hx)

private lemma invtSubmodule_topologicalClosure (U : Submodule ℂ LatticeHilbert)
    (A : LatticeHilbert →L[ℂ] LatticeHilbert)
    (hU : U ∈ Module.End.invtSubmodule (A : Module.End ℂ LatticeHilbert)) :
    U.topologicalClosure ∈ Module.End.invtSubmodule (A : Module.End ℂ LatticeHilbert) := by
  change U.topologicalClosure ≤ U.topologicalClosure.comap (A : LatticeHilbert →ₗ[ℂ] LatticeHilbert)
  exact Submodule.topologicalClosure_minimal U
    (fun x hx => Submodule.le_topologicalClosure U (hU hx))
    ((Submodule.isClosed_topologicalClosure U).preimage A.continuous)

private lemma isClosed_range_of_isIdempotent {P : LatticeHilbert →L[ℂ] LatticeHilbert}
    (hP : IsIdempotentElem P) :
    IsClosed
      ((LinearMap.range (P : LatticeHilbert →ₗ[ℂ] LatticeHilbert)) : Set LatticeHilbert) := by
  have hran : (LinearMap.range (P : LatticeHilbert →ₗ[ℂ] LatticeHilbert) : Set LatticeHilbert) =
      ((1 : LatticeHilbert →L[ℂ] LatticeHilbert) - P) ⁻¹' {0} := by
    ext z
    simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_preimage, Set.mem_singleton_iff,
      ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self]
    refine ⟨fun ⟨y, hy⟩ => ?_, fun h => ⟨z, (sub_eq_zero.mp h).symm⟩⟩
    rw [← hy]; change P y - (P * P) y = 0; rw [hP.eq, sub_self]
  rw [hran]
  exact isClosed_singleton.preimage ((1 : LatticeHilbert →L[ℂ] LatticeHilbert) - P).continuous

/-- General von Neumann algebra projection equivalence: if `E ∈ M` is a star-projection and
`W ∈ M` is an isometry with `E * W = W`, then there exists an isometry `V ∈ M` with
`V * star V = E`. -/
theorem exists_isometry_range_eq_of_isometry_le
    {M : VonNeumannAlgebra LatticeHilbert} {E W : LatticeHilbert →L[ℂ] LatticeHilbert}
    (hE_mem : E ∈ M) (hE_proj : IsStarProjection E)
    (hW_mem : W ∈ M) (hW_iso : star W * W = 1) (hEW : E * W = W) :
    ∃ V ∈ M, star V * V = 1 ∧ V * star V = E := by
  have h1EW : (1 - E) * W = 0 := by rw [sub_mul, one_mul, hEW, sub_self]
  have hW_pow_iso : ∀ n : ℕ, star W ^ n * W ^ n = 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      calc star W ^ (n + 1) * W ^ (n + 1)
        _ = star W ^ n * (star W * W) * W ^ n := by
          rw [pow_succ, pow_succ']; simp only [mul_assoc]
        _ = 1 := by rw [hW_iso, mul_one, ih]
  let Qop : ℕ → (LatticeHilbert →L[ℂ] LatticeHilbert) :=
    fun n => W ^ n * (1 - E) * star W ^ n
  have hQop_mem : ∀ n, Qop n ∈ M := fun n =>
    mul_mem (mul_mem (pow_mem hW_mem n) (sub_mem (one_mem M) hE_mem))
      (pow_mem (star_mem hW_mem) n)
  have hQop_mul_zero : ∀ m n : ℕ, m < n → Qop m * Qop n = 0 := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    have hpow : star W ^ m * W ^ (m + k + 1) = W * W ^ k := by
      rw [show m + k + 1 = m + (1 + k) by omega, pow_add, pow_add, pow_one, ← mul_assoc,
        hW_pow_iso m, one_mul]
    calc Qop m * Qop (m + k + 1)
      _ = W ^ m * (1 - E) * (star W ^ m * W ^ (m + k + 1)) * (1 - E) * star W ^ (m + k + 1) := by
        simp only [Qop, mul_assoc]
      _ = W ^ m * ((1 - E) * W) * W ^ k * (1 - E) * star W ^ (m + k + 1) := by
        rw [hpow]; simp only [mul_assoc]
      _ = 0 := by rw [h1EW, mul_zero, zero_mul, zero_mul, zero_mul]
  let K : Submodule ℂ LatticeHilbert :=
    (⨆ n : ℕ, LinearMap.range (Qop n : LatticeHilbert →ₗ[ℂ] LatticeHilbert)).topologicalClosure
  let K₁ : Submodule ℂ LatticeHilbert :=
    (⨆ n : ℕ, LinearMap.range
      (Qop (n + 1) : LatticeHilbert →ₗ[ℂ] LatticeHilbert)).topologicalClosure
  let Q : LatticeHilbert →L[ℂ] LatticeHilbert := K.starProjection
  let Q₁ : LatticeHilbert →L[ℂ] LatticeHilbert := K₁.starProjection
  have hQ_proj : IsStarProjection Q := isStarProjection_starProjection
  have hQ₁_proj : IsStarProjection Q₁ := isStarProjection_starProjection
  have hQ_mem : Q ∈ M := by
    rw [VonNeumannAlgebra.IsStarProjection.mem_iff hQ_proj]
    intro y hy
    rw [Submodule.range_starProjection]
    refine invtSubmodule_topologicalClosure _ y (invtSubmodule_iSup _ y fun n => ?_)
    rintro _ ⟨x, rfl⟩
    refine ⟨y x, ?_⟩
    have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hy (Qop n) (hQop_mem n)
    change (Qop n * y) x = (y * Qop n) x
    rw [hcomm]
  have hQ₁_mem : Q₁ ∈ M := by
    rw [VonNeumannAlgebra.IsStarProjection.mem_iff hQ₁_proj]
    intro y hy
    rw [Submodule.range_starProjection]
    refine invtSubmodule_topologicalClosure _ y (invtSubmodule_iSup _ y fun n => ?_)
    rintro _ ⟨x, rfl⟩
    refine ⟨y x, ?_⟩
    have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hy (Qop (n + 1)) (hQop_mem (n + 1))
    change (Qop (n + 1) * y) x = (y * Qop (n + 1)) x
    rw [hcomm]
  have h1E_proj : IsStarProjection (1 - E) := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, sub_mul, one_mul, mul_sub, mul_one, hE_proj.isIdempotentElem.eq]
      abel
    · rw [IsSelfAdjoint, star_sub, star_one, hE_proj.isSelfAdjoint.star_eq]
  have h1E_Q₁ : (1 - E) * Q₁ = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    have hQ₁x : Q₁ x ∈ K₁ := Submodule.starProjection_apply_mem K₁ x
    change (1 - E) (Q₁ x) = 0
    suffices hker : K₁ ≤ LinearMap.ker ((1 - E : LatticeHilbert →L[ℂ] LatticeHilbert) :
        LatticeHilbert →ₗ[ℂ] LatticeHilbert) from hker hQ₁x
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun n => ?_)
      (isClosed_singleton.preimage (1 - E).continuous)
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    change (Qop 0 * Qop (n + 1)) y = 0
    rw [hQop_mul_zero 0 (n + 1) (Nat.zero_lt_succ n), zero_apply]
  have hQ₁_1E : Q₁ * (1 - E) = 0 := by
    rw [← star_star (Q₁ * (1 - E)), star_mul, h1E_proj.isSelfAdjoint.star_eq,
      hQ₁_proj.isSelfAdjoint.star_eq, h1E_Q₁, star_zero]
  have hsum_proj : IsStarProjection ((1 - E) + Q₁) := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, add_mul, mul_add, mul_add, h1E_proj.isIdempotentElem.eq,
        hQ₁_proj.isIdempotentElem.eq, h1E_Q₁, hQ₁_1E, add_zero, zero_add]
    · rw [IsSelfAdjoint, star_add, h1E_proj.isSelfAdjoint.star_eq, hQ₁_proj.isSelfAdjoint.star_eq]
  have hQ_eq : Q = (1 - E) + Q₁ := by
    rw [ContinuousLinearMap.IsStarProjection.ext_iff hQ_proj hsum_proj,
      Submodule.range_starProjection]
    refine le_antisymm ?_ ?_
    · refine Submodule.topologicalClosure_minimal _ (iSup_le fun n => ?_)
        (isClosed_range_of_isIdempotent hsum_proj.isIdempotentElem)
      cases n with
      | zero =>
        rintro _ ⟨y, rfl⟩
        refine ⟨(1 - E) y, ?_⟩
        have h1 : (1 - E) * (1 - E) = 1 - E := h1E_proj.isIdempotentElem.eq
        change ((1 - E) * (1 - E) + Q₁ * (1 - E)) y = (1 - E) y
        rw [h1, hQ₁_1E, add_zero]
      | succ n =>
        rintro _ ⟨y, rfl⟩
        have hmem : Qop (n + 1) y ∈ K₁ := Submodule.le_topologicalClosure _
          (le_iSup (fun m => LinearMap.range (Qop (m + 1) :
            LatticeHilbert →ₗ[ℂ] LatticeHilbert)) n ⟨y, rfl⟩)
        have hfix : Q₁ (Qop (n + 1) y) = Qop (n + 1) y := by
          rw [← Submodule.range_starProjection K₁] at hmem
          obtain ⟨z, hz⟩ := hmem
          rw [← hz]; change (Q₁ * Q₁) z = Q₁ z; rw [hQ₁_proj.isIdempotentElem.eq]
        refine ⟨Qop (n + 1) y, ?_⟩
        change (1 - E) (Qop (n + 1) y) + Q₁ (Qop (n + 1) y) = Qop (n + 1) y
        have hzero : (1 - E) (Qop (n + 1) y) = 0 := by
          change (Qop 0 * Qop (n + 1)) y = 0
          rw [hQop_mul_zero 0 (n + 1) (Nat.zero_lt_succ n), zero_apply]
        rw [hzero, zero_add, hfix]
    · rintro _ ⟨y, rfl⟩
      change (1 - E) y + Q₁ y ∈ K
      refine K.add_mem ?_ ?_
      · exact Submodule.le_topologicalClosure _
          (le_iSup (fun m => LinearMap.range
            (Qop m : LatticeHilbert →ₗ[ℂ] LatticeHilbert)) 0 ⟨y, rfl⟩)
      · have hK₁K : K₁ ≤ K := Submodule.topologicalClosure_mono (iSup_le fun n =>
          le_iSup (fun m => LinearMap.range
            (Qop m : LatticeHilbert →ₗ[ℂ] LatticeHilbert)) (n + 1))
        exact hK₁K (Submodule.starProjection_apply_mem K₁ y)
  have hK_map : ∀ x ∈ K, W x ∈ K₁ := by
    intro x hx
    revert x hx
    change K ≤ K₁.comap (W : LatticeHilbert →ₗ[ℂ] LatticeHilbert)
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun n => ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage W.continuous)
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap]
    have heq : W (Qop n y) = Qop (n + 1) (W y) := by
      change (W * Qop n) y = (Qop (n + 1) * W) y
      congr 1
      calc W * Qop n
        _ = W * (W ^ n * (1 - E) * star W ^ n) * (star W * W) := by
          rw [hW_iso, mul_one]
        _ = W ^ (n + 1) * (1 - E) * (star W ^ n * star W) * W := by
          rw [pow_succ']; simp only [mul_assoc]
        _ = W ^ (n + 1) * (1 - E) * star W ^ (n + 1) * W := by rw [← pow_succ]
    change W (Qop n y) ∈ K₁
    rw [heq]
    exact Submodule.le_topologicalClosure _
      (le_iSup (fun m => LinearMap.range (Qop (m + 1) :
        LatticeHilbert →ₗ[ℂ] LatticeHilbert)) n ⟨W y, rfl⟩)
  have hK₁_map : ∀ x ∈ K₁, star W x ∈ K := by
    intro x hx
    revert x hx
    change K₁ ≤ K.comap ((star W : LatticeHilbert →L[ℂ] LatticeHilbert) :
      LatticeHilbert →ₗ[ℂ] LatticeHilbert)
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun n => ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage (star W).continuous)
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap]
    have heq : (star W) (Qop (n + 1) y) = Qop n ((star W) y) := by
      change (star W * Qop (n + 1)) y = (Qop n * star W) y
      congr 1
      calc star W * Qop (n + 1)
        _ = (star W * W) * W ^ n * (1 - E) * (star W ^ n * star W) := by
          dsimp only [Qop]; rw [pow_succ', pow_succ]; simp only [mul_assoc]
        _ = Qop n * star W := by rw [hW_iso, one_mul]; simp only [Qop, mul_assoc]
    change (star W) (Qop (n + 1) y) ∈ K
    rw [heq]
    exact Submodule.le_topologicalClosure _
      (le_iSup (fun m => LinearMap.range (Qop m :
        LatticeHilbert →ₗ[ℂ] LatticeHilbert)) n ⟨(star W) y, rfl⟩)
  have hWQ : W * Q = Q₁ * W := by
    have hQ₁WQ : Q₁ * W * Q = W * Q := by
      refine ContinuousLinearMap.ext fun x => ?_
      have hmem : W (Q x) ∈ K₁ := hK_map (Q x) (Submodule.starProjection_apply_mem K x)
      rw [← Submodule.range_starProjection K₁] at hmem
      obtain ⟨z, hz⟩ := hmem
      change Q₁ (W (Q x)) = W (Q x)
      rw [← hz]; change (Q₁ * Q₁) z = Q₁ z; rw [hQ₁_proj.isIdempotentElem.eq]
    have hQ_starW_Q₁ : Q * star W * Q₁ = star W * Q₁ := by
      refine ContinuousLinearMap.ext fun x => ?_
      have hmem : (star W) (Q₁ x) ∈ K := hK₁_map (Q₁ x) (Submodule.starProjection_apply_mem K₁ x)
      rw [← Submodule.range_starProjection K] at hmem
      obtain ⟨z, hz⟩ := hmem
      change Q ((star W) (Q₁ x)) = (star W) (Q₁ x)
      rw [← hz]; change (Q * Q) z = Q z; rw [hQ_proj.isIdempotentElem.eq]
    have hQ₁WQ_eq : Q₁ * W * Q = Q₁ * W := by
      have hst := congrArg Star.star hQ_starW_Q₁
      simpa [star_mul, hQ_proj.isSelfAdjoint.star_eq, hQ₁_proj.isSelfAdjoint.star_eq,
        mul_assoc] using hst
    exact hQ₁WQ.symm.trans hQ₁WQ_eq
  have hQ₁_in_W : W * star W * Q₁ = Q₁ := by
    refine ContinuousLinearMap.ext fun x => ?_
    have hmem : Q₁ x ∈ K₁ := Submodule.starProjection_apply_mem K₁ x
    have hWidem : IsIdempotentElem (W * star W) := by
      rw [IsIdempotentElem]
      calc (W * star W) * (W * star W) = W * (star W * W) * star W := by simp only [mul_assoc]
        _ = W * star W := by rw [hW_iso, mul_one]
    suffices hran : K₁ ≤ LinearMap.range
        ((W * star W : LatticeHilbert →L[ℂ] LatticeHilbert) :
          LatticeHilbert →ₗ[ℂ] LatticeHilbert) by
      obtain ⟨y, hy⟩ := hran hmem
      change (W * star W) (Q₁ x) = Q₁ x
      rw [← hy]; change ((W * star W) * (W * star W)) y = (W * star W) y; rw [hWidem.eq]
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun n => ?_)
      (isClosed_range_of_isIdempotent hWidem)
    rintro _ ⟨y, rfl⟩
    refine ⟨(W ^ (n + 1) * (1 - E) * star W ^ (n + 1)) y, ?_⟩
    change ((W * star W) * (W ^ (n + 1) * (1 - E) * star W ^ (n + 1))) y = Qop (n + 1) y
    congr 1
    calc (W * star W) * (W ^ (n + 1) * (1 - E) * star W ^ (n + 1))
      _ = W * (star W * W) * W ^ n * (1 - E) * star W ^ (n + 1) := by
        rw [pow_succ']; simp only [mul_assoc]
      _ = Qop (n + 1) := by rw [hW_iso, mul_one, ← pow_succ']
  have hQ_Q₁ : Q * Q₁ = Q₁ := by
    rw [hQ_eq, add_mul, h1E_Q₁, hQ₁_proj.isIdempotentElem.eq, zero_add]
  let V : LatticeHilbert →L[ℂ] LatticeHilbert := (1 - Q) + W * Q
  refine ⟨V, add_mem (sub_mem (one_mem M) hQ_mem) (mul_mem hW_mem hQ_mem), ?_, ?_⟩
  · have hstarV : star V = (1 - Q) + Q * star W := by
      simp [V, hQ_proj.isSelfAdjoint.star_eq]
    have h1Q_WQ : (1 - Q) * (W * Q) = 0 := by
      rw [hWQ, ← mul_assoc, sub_mul, one_mul, hQ_Q₁, sub_self, zero_mul]
    have hQW_1Q : (Q * star W) * (1 - Q) = 0 := by
      have := congrArg Star.star h1Q_WQ
      simpa [star_mul, hQ_proj.isSelfAdjoint.star_eq, mul_assoc] using this
    calc star V * V
      _ = (1 - Q) * (1 - Q) + (1 - Q) * (W * Q) +
          (Q * star W) * (1 - Q) + (Q * star W) * (W * Q) := by
        rw [hstarV]; simp only [V, add_mul, mul_add]; abel
      _ = (1 - Q) + Q * (star W * W) * Q := by
        have h1Q_sq : (1 - Q) * (1 - Q) = 1 - Q := by
          rw [sub_mul, one_mul, mul_sub, mul_one, hQ_proj.isIdempotentElem.eq]; abel
        rw [h1Q_sq, h1Q_WQ, hQW_1Q, add_zero, add_zero]
        simp only [mul_assoc]
      _ = 1 := by rw [hW_iso, mul_one, hQ_proj.isIdempotentElem.eq]; abel
  · have hstarV : star V = (1 - Q) + Q * star W := by
      simp [V, hQ_proj.isSelfAdjoint.star_eq]
    have h1Q_Q : (1 - Q) * Q = 0 := by rw [sub_mul, one_mul, hQ_proj.isIdempotentElem.eq, sub_self]
    have hQ_1Q : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hQ_proj.isIdempotentElem.eq, sub_self]
    calc V * star V
      _ = (1 - Q) * (1 - Q) + (1 - Q) * (Q * star W) +
          (W * Q) * (1 - Q) + (W * Q) * (Q * star W) := by
        rw [hstarV]; simp only [V, add_mul, mul_add]; abel
      _ = (1 - Q) + (W * Q) * star W := by
        have h1Q_sq : (1 - Q) * (1 - Q) = 1 - Q := by
          rw [sub_mul, one_mul, mul_sub, mul_one, hQ_proj.isIdempotentElem.eq]; abel
        rw [h1Q_sq, ← mul_assoc (1 - Q) Q (star W), h1Q_Q, zero_mul, add_zero,
          mul_assoc W Q (1 - Q), hQ_1Q, mul_zero, add_zero,
          mul_assoc W Q (Q * star W), ← mul_assoc Q Q (star W), hQ_proj.isIdempotentElem.eq]
        simp only [mul_assoc]
      _ = (1 - Q) + Q₁ := by
        rw [hWQ, mul_assoc Q₁ W (star W)]
        have hQ₁_right : Q₁ * (W * star W) = Q₁ := by
          have := congrArg Star.star hQ₁_in_W
          simpa [star_mul, hQ₁_proj.isSelfAdjoint.star_eq, mul_assoc] using this
        rw [hQ₁_right]
      _ = E := by rw [hQ_eq]; abel

end ProjectionEquivalence

end Papers.arxiv_2306_08449
