module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Potts, Pascal Schröter, "ANOVA
   approximation with mixed tensor product basis on scattered points", arXiv:2306.09174,
   https://arxiv.org/abs/2306.09174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09174.MixedBasis

/-!
# Analytic Sensitivity Indices: Product Factorization and Section 5 Basis Coefficients

Formalization of product-coefficient factorization, coordinate dependence, Section 5.1
(`\label{sec:5.1}`, lines 764–778), and the Section 5.2 / Appendix A 1D basis functions and
coefficients (`\label{sec:5.2}`, lines 937–954; `\label{c:1}`, lines 1141–1225) of Potts &
Schröter, *ANOVA approximation with mixed tensor product basis on scattered points*
(`NFMT.tex`), built on `Papers.«arxiv-2306.09174».MixedBasis`.
Closed-form `f_2` coefficients, errata, norms, variances, and global sensitivity indices follow in
`Papers.«arxiv-2306.09174».AnalyticSensitivityValues`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2306.09174»`:

* **Product factorization and coordinate dependence**:
  `mixedHilbertBasis_repr_L2piMul`, `mixedHilbertBasis_repr_toLp_piContinuousMap`,
  `mixedHilbertBasis_repr_toLp_prod`, `mixedHilbertBasis_repr_toLp_prod_of_memLp`,
  `mixedHilbertBasis_repr_toLp_eq_zero_of_dependsOn`, `anovaTerm_toLp_eq_zero_of_dependsOn`.
* **Section 5.1 (`f_1`, empirical MSE)**: `empiricalMse`, `nfmtSig1`, `cubeToMixedDomain1`,
  `nfmtF1`, `nfmtF1_eq_on_cube`, `nfmtF1_periodic_dim0`, `nfmtF1Lp`,
  `anovaTerm_nfmtF1Lp_eq_zero`.
* **Section 5.2 & Appendix A (`f_2` domain, function, and 1D basis coefficients)**: `nfmtSig2`,
  `cubeToMixedDomain2`, `mixedIndex2`, `nfmtF2`, `nfmtF2_eq_on_cube`, `nfmtF2_periodic_dim0`,
  `nfmtF2_periodic_dim1`, `dependsOn_nfmtF2`, `nfmtF2Lp`, `gExp1`–`gExp4`, `gCos1`–`gCos3`,
  `repr_gExp*`, `repr_gCos*`.

## Source correspondence

* `NFMT.tex`: `\label{sec:5}` (lines 764–768), `\label{sec:5.1}`
  (lines 769–778), `\label{sec:5.2}` (lines 937–954), and `\label{c:1}` (lines 1141–1225).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_09174

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

/-! ### 1. General Product-Coefficient Factorization and Coordinate Dependence -/

section ProductFactorization

private def defaultDomainPoint : (k : BasisKind) → k.Domain
  | .exp => 0 | .cos => 0 | .alg => 0

/-- Mixed Hilbert-basis coordinates of `TauCeti.L2piMul F` factor coordinatewise. -/
@[simp]
theorem mixedHilbertBasis_repr_L2piMul {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (F : ∀ j : ι, Lp ℂ 2 (sig j).measure) (k : MixedIndex sig) :
    (mixedHilbertBasis sig).repr (TauCeti.L2piMul F) k =
      ∏ j, (sig j).hilbertBasis.repr (F j) (k j) := by
  rw [mixedHilbertBasis_def, TauCeti.piHilbertBasis_repr_L2piMul]

private theorem toLp_prod_eq_L2piMul_of_memLp {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    {g : ∀ j : ι, (sig j).Domain → ℂ} (hg : ∀ j, MemLp (g j) 2 (sig j).measure) :
    (TauCeti.memLp_pi_prod hg).toLp (fun x ↦ ∏ j, g j (x j)) =
      TauCeti.L2piMul fun j ↦ (hg j).toLp (g j) := by
  refine Lp.ext ?_
  have hcomp : ∀ j : ι, (fun x : MixedDomain sig ↦ ((hg j).toLp (g j)) (x j)) =ᵐ[mixedMeasure sig]
      fun x ↦ g j (x j) := fun j ↦
    (Measure.quasiMeasurePreserving_eval (fun i ↦ (sig i).measure) j).tendsto_ae (hg j).coeFn_toLp
  filter_upwards [(TauCeti.memLp_pi_prod hg).coeFn_toLp,
    TauCeti.coeFn_L2piMul (fun j ↦ (hg j).toLp (g j)), ae_all_iff.mpr hcomp] with x h1 h2 h3
  rw [h1, h2]; exact Finset.prod_congr rfl fun j _ ↦ (h3 j).symm

/-- Mixed Hilbert-basis coordinates of a product of `L²` measurable functions factor
coordinatewise. -/
theorem mixedHilbertBasis_repr_toLp_prod_of_memLp {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    {g : ∀ j : ι, (sig j).Domain → ℂ} (hg : ∀ j, MemLp (g j) 2 (sig j).measure)
    (k : MixedIndex sig) :
    (mixedHilbertBasis sig).repr
        ((TauCeti.memLp_pi_prod hg).toLp (fun x ↦ ∏ j, g j (x j))) k =
      ∏ j, (sig j).hilbertBasis.repr ((hg j).toLp (g j)) (k j) := by
  rw [toLp_prod_eq_L2piMul_of_memLp, mixedHilbertBasis_repr_L2piMul]

/-- Mixed Hilbert-basis coordinates of a product of continuous 1D maps factor coordinatewise. -/
theorem mixedHilbertBasis_repr_toLp_prod {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (g : ∀ j : ι, C((sig j).Domain, ℂ)) (k : MixedIndex sig) :
    (mixedHilbertBasis sig).repr (ContinuousMap.toLp 2 (mixedMeasure sig) ℂ
        { toFun := fun x ↦ ∏ j, g j (x j), continuous_toFun := by fun_prop }) k =
      ∏ j, (sig j).hilbertBasis.repr (ContinuousMap.toLp 2 (sig j).measure ℂ (g j)) (k j) := by
  have hlp : ContinuousMap.toLp 2 (mixedMeasure sig) ℂ
        { toFun := fun x ↦ ∏ j, g j (x j), continuous_toFun := by fun_prop } =
      TauCeti.L2piMul fun j ↦ ContinuousMap.toLp 2 (sig j).measure ℂ (g j) := by
    refine Lp.ext ?_
    have hcomp : ∀ j : ι, (fun x : MixedDomain sig ↦
          (ContinuousMap.toLp 2 (sig j).measure ℂ (g j)) (x j)) =ᵐ[mixedMeasure sig]
          fun x ↦ g j (x j) := fun j ↦
      (Measure.quasiMeasurePreserving_eval (fun i ↦ (sig i).measure) j).tendsto_ae
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sig j).measure (g j))
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (mixedMeasure sig)
        { toFun := fun x ↦ ∏ j, g j (x j), continuous_toFun := by fun_prop },
      TauCeti.coeFn_L2piMul fun j ↦ ContinuousMap.toLp 2 (sig j).measure ℂ (g j),
      ae_all_iff.mpr hcomp] with x h1 h2 h3
    rw [h1, h2]; exact Finset.prod_congr rfl fun j _ ↦ (h3 j).symm
  rw [hlp, mixedHilbertBasis_repr_L2piMul]

/-- Mixed Hilbert-basis coordinates of `piContinuousMap (fun j ↦ Function.const Unit (g j)) 0`
factor coordinatewise. -/
theorem mixedHilbertBasis_repr_toLp_piContinuousMap {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (g : ∀ j : ι, C((sig j).Domain, ℂ)) (k : MixedIndex sig) :
    (mixedHilbertBasis sig).repr (ContinuousMap.toLp 2 (mixedMeasure sig) ℂ
        (piContinuousMap (fun j ↦ Function.const Unit (g j)) 0)) k =
      ∏ j, (sig j).hilbertBasis.repr (ContinuousMap.toLp 2 (sig j).measure ℂ (g j)) (k j) := by
  have hpi : piContinuousMap (fun j ↦ Function.const Unit (g j)) 0 =
      { toFun := fun x ↦ ∏ j, g j (x j), continuous_toFun := by fun_prop } := by
    ext x; simp [piContinuousMap_apply]
  rw [hpi]; exact mixedHilbertBasis_repr_toLp_prod sig g k

/-- If `g : C(MixedDomain sig, ℂ)` depends only on coordinates in `S`, then its mixed
Hilbert-basis coefficient vanishes whenever `¬ coeffSupp k ⊆ S`. -/
theorem mixedHilbertBasis_repr_toLp_eq_zero_of_dependsOn {ι : Type*} [Fintype ι]
    (sig : ι → BasisKind) {S : Finset ι} {g : C(MixedDomain sig, ℂ)}
    (hg : DependsOn (g : MixedDomain sig → ℂ) (S : Set ι)) {k : MixedIndex sig}
    (hk : ¬ Function.coeffSupp k ⊆ S) :
    (mixedHilbertBasis sig).repr (ContinuousMap.toLp 2 (mixedMeasure sig) ℂ g) k = 0 := by
  classical
  let proj : MixedDomain sig → ∀ i : {i // i ∈ S}, (sig i.1).Domain := fun x i ↦ x i.1
  let μS : Measure (∀ i : {i // i ∈ S}, (sig i.1).Domain) :=
    Measure.pi fun i ↦ (sig i.1).measure
  have hmp : MeasurePreserving proj (mixedMeasure sig) μS :=
    TauCeti.measurePreserving_pi_comp_embedding (fun j ↦ (sig j).measure)
      (Function.Embedding.subtype _)
  let gS : C(∀ i : {i // i ∈ S}, (sig i.1).Domain, ℂ) :=
    { toFun := fun y ↦ g (fun j ↦ if hj : j ∈ S then y ⟨j, hj⟩ else defaultDomainPoint (sig j))
      continuous_toFun := g.continuous.comp (continuous_pi fun j ↦ by
        by_cases hj : j ∈ S
        · simp only [hj, ↓reduceDIte]; fun_prop
        · simp only [hj, ↓reduceDIte]; exact continuous_const) }
  let T := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ proj hmp
  let v := ContinuousMap.toLp 2 μS ℂ gS
  have hTv : T v = ContinuousMap.toLp 2 (mixedMeasure sig) ℂ g := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving v hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μS gS),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (mixedMeasure sig) g] with x hx1 hx2 hx3
    rw [show (T v : MixedDomain sig → ℂ) x = _ from hx1, hx2, hx3]
    exact hg fun j hj ↦ by simp only [proj, Finset.mem_coe.mp hj, ↓reduceDIte]
  let bS := TauCeti.piHilbertBasis fun i : {i // i ∈ S} ↦ (sig i.1).hilbertBasis
  have hbasis_orth : ∀ m : ∀ i : {i // i ∈ S}, (sig i.1).Index,
      inner ℂ (mixedHilbertBasis sig k) (T (bS m)) = 0 := by
    intro m
    let k' : MixedIndex sig := fun j ↦ if hj : j ∈ S then m ⟨j, hj⟩ else 0
    have hTb : T (bS m) = mixedHilbertBasis sig k' := by
      refine Lp.ext ?_
      have hae0 : ∀ᵐ x : MixedDomain sig ∂mixedMeasure sig,
          ∀ j, j ∉ S → (sig j).hilbertBasis (k' j) (x j) = 1 := by
        rw [ae_all_iff]; intro j; by_cases hj : j ∈ S
        · exact ae_of_all _ fun _ hnj ↦ absurd hj hnj
        · have hq := (Measure.quasiMeasurePreserving_eval (fun i ↦ (sig i).measure) j).tendsto_ae
          filter_upwards [hq (sig j).hilbertBasis_zero_ae_one] with x hx _; simpa [k', hj] using hx
      have hm_ae := TauCeti.coeFn_piHilbertBasis (fun i : {i // i ∈ S} ↦ (sig i.1).hilbertBasis) m
      have hk_ae := mixedHilbertBasis_def sig ▸
        TauCeti.coeFn_piHilbertBasis (fun j ↦ (sig j).hilbertBasis) k'
      filter_upwards [Lp.coeFn_compMeasurePreserving (bS m) hmp,
        hmp.quasiMeasurePreserving.ae_eq_comp hm_ae, hk_ae, hae0] with x hx1 hx2 hx3 hx0
      rw [show (T (bS m) : MixedDomain sig → ℂ) x = _ from hx1, hx2, hx3]
      have hprod : (∏ i : {i // i ∈ S}, (sig i.1).hilbertBasis (m i) (proj x i)) =
          ∏ j ∈ S, (sig j).hilbertBasis (k' j) (x j) := by
        rw [← Finset.prod_coe_sort S fun j ↦ (sig j).hilbertBasis (k' j) (x j)]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [proj, k', i.2]
      rw [Function.comp_apply, hprod]
      exact Finset.prod_subset (Finset.subset_univ S) fun j _ hnj ↦ hx0 j hnj
    rw [hTb]; refine (mixedHilbertBasis sig).orthonormal.2 fun hkk' ↦ hk fun j hj ↦ ?_
    by_contra hjS; exact (Function.mem_coeffSupp_iff k j).mp hj (by simp [hkk', k', hjS])
  have hsum : HasSum (fun _ : ∀ i : {i // i ∈ S}, (sig i.1).Index ↦ (0 : ℂ))
      (inner ℂ (mixedHilbertBasis sig k) (T v)) := by
    let L := (innerSL ℂ (mixedHilbertBasis sig k)).comp T.toContinuousLinearMap
    refine ((bS.hasSum_repr v).mapL L).congr_fun fun m ↦ ?_
    change 0 = L (bS.repr v m • bS m)
    rw [L.map_smul, smul_eq_mul, show L (bS m) = 0 from hbasis_orth m, mul_zero]
  rw [← hTv, HilbertBasis.repr_apply_apply]; exact (hasSum_zero.unique hsum).symm

/-- If `g : C(MixedDomain sig, ℂ)` depends only on `S` and `¬ u ⊆ S`, then `anovaTerm ... u`
annihilates `ContinuousMap.toLp 2 (mixedMeasure sig) ℂ g`. -/
theorem anovaTerm_toLp_eq_zero_of_dependsOn {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    {S : Finset ι} {g : C(MixedDomain sig, ℂ)}
    (hg : DependsOn (g : MixedDomain sig → ℂ) (S : Set ι)) {u : Finset ι} (hu : ¬ u ⊆ S) :
    anovaTerm (fun j ↦ (sig j).measure) (fun j ↦ (sig j).hilbertBasis) u
        (ContinuousMap.toLp 2 (mixedMeasure sig) ℂ g) = 0 := by
  classical
  refine (mixedHilbertBasis sig).repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, mixedHilbertBasis_def, repr_anovaTerm]
  split_ifs with hku
  · rw [← mixedHilbertBasis_def]
    exact mixedHilbertBasis_repr_toLp_eq_zero_of_dependsOn sig hg (fun hkS ↦ hu (hku ▸ hkS))
  · rfl

end ProductFactorization

/-! ### 2. Section 5.1: Empirical MSE and Synthetic Function `f_1` -/

section Section51

/-- Empirical mean squared error `\mathrm{MSE}(f, g, \mathcal{X})` across `nodes : ιX → α`,
guarded to `0` when `Fintype.card ιX = 0`. -/
def empiricalMse {α ιX : Type*} [Fintype ιX] (nodes : ιX → α) (f g : α → ℂ) : ℝ :=
  if Fintype.card ιX = 0 then 0
  else (Fintype.card ιX : ℝ)⁻¹ * ∑ j, ‖f (nodes j) - g (nodes j)‖ ^ 2

/-- Defining equation for `empiricalMse`. -/
theorem empiricalMse_def {α ιX : Type*} [Fintype ιX] (nodes : ιX → α) (f g : α → ℂ) :
    empiricalMse nodes f g = if Fintype.card ιX = 0 then 0
      else (Fintype.card ιX : ℝ)⁻¹ * ∑ j, ‖f (nodes j) - g (nodes j)‖ ^ 2 := by
  unfold empiricalMse; rfl

/-- `empiricalMse` is always nonnegative. -/
theorem empiricalMse_nonneg {α ιX : Type*} [Fintype ιX] (nodes : ιX → α) (f g : α → ℂ) :
    0 ≤ empiricalMse nodes f g := by rw [empiricalMse_def]; split_ifs <;> positivity

@[simp] theorem empiricalMse_self {α ιX : Type*} [Fintype ιX] (nodes : ιX → α) (f : α → ℂ) :
    empiricalMse nodes f f = 0 := by rw [empiricalMse_def]; split_ifs <;> simp

/-- For `Fintype.card ιX ≠ 0`, `empiricalMse nodes f g = 0` iff `f` and `g` agree at all nodes. -/
theorem empiricalMse_eq_zero_iff {α ιX : Type*} [Fintype ιX] (nodes : ιX → α)
    (hcard : Fintype.card ιX ≠ 0) (f g : α → ℂ) :
    empiricalMse nodes f g = 0 ↔ ∀ j, f (nodes j) = g (nodes j) := by
  rw [empiricalMse_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcard]
  have hpos : (0 : ℝ) < (Fintype.card ιX : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))
  rw [mul_eq_zero, or_iff_right hpos.ne', Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Mixed 4-dimensional basis signature `(\exp, \alg, \cos, \alg)^\top`. -/
@[reducible, expose] def nfmtSig1 : Fin 4 → BasisKind
  | ⟨0, _⟩ => .exp | ⟨1, _⟩ => .alg | ⟨2, _⟩ => .cos | ⟨3, _⟩ => .alg
/-- Defining equation for `nfmtSig1`. -/
theorem nfmtSig1_def : nfmtSig1 = ![.exp, .alg, .cos, .alg] := by ext i; fin_cases i <;> rfl

/-- Embedding of `[0, 1]^4` (`Fin 4 → unitInterval`) into `MixedDomain nfmtSig1`. -/
@[expose] def cubeToMixedDomain1 (x : Fin 4 → unitInterval) : MixedDomain nfmtSig1
  | ⟨0, _⟩ => ((x 0 : ℝ) : AddCircle (1 : ℝ)) | ⟨1, _⟩ => x 1 | ⟨2, _⟩ => x 2 | ⟨3, _⟩ => x 3
/-- Defining equation for `cubeToMixedDomain1`. -/
theorem cubeToMixedDomain1_def (x : Fin 4 → unitInterval) :
    cubeToMixedDomain1 x = fun j : Fin 4 ↦ match j with
      | ⟨0, _⟩ => ((x 0 : ℝ) : AddCircle (1 : ℝ)) | ⟨1, _⟩ => x 1
      | ⟨2, _⟩ => x 2 | ⟨3, _⟩ => x 3 := by unfold cubeToMixedDomain1; rfl
@[simp] theorem cubeToMixedDomain1_zero (x : Fin 4 → unitInterval) :
    cubeToMixedDomain1 x 0 = ((x 0 : ℝ) : AddCircle (1 : ℝ)) := rfl
@[simp] theorem cubeToMixedDomain1_one (x : Fin 4 → unitInterval) :
    cubeToMixedDomain1 x 1 = x 1 := rfl
@[simp] theorem cubeToMixedDomain1_two (x : Fin 4 → unitInterval) :
    cubeToMixedDomain1 x 2 = x 2 := rfl
@[simp] theorem cubeToMixedDomain1_three (x : Fin 4 → unitInterval) :
    cubeToMixedDomain1 x 3 = x 3 := rfl

private lemma fourier_one_coe_im (t : ℝ) :
    (_root_.fourier (T := (1 : ℝ)) 1 (t : AddCircle (1 : ℝ))).im = Real.sin (2 * Real.pi * t) := by
  rw [_root_.fourier_coe_apply]
  rw [show (2 : ℂ) * Real.pi * Complex.I * (1 : ℤ) * t / (1 : ℝ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_im (2 * Real.pi * t)

/-- Synthetic 4-dimensional test function `f_1` on `MixedDomain nfmtSig1`. -/
@[expose]
def nfmtF1 : C(MixedDomain nfmtSig1, ℂ) where
  toFun x := Complex.exp (((_root_.fourier (T := (1 : ℝ)) 1 (x 0)).im * (x 1 : ℝ) : ℝ) : ℂ) +
      (Real.cos (Real.pi * (x 2 : ℝ)) : ℂ) * ((x 3 : ℝ) : ℂ) ^ 2 +
      (1 / 10 : ℂ) * (((_root_.fourier (T := (1 : ℝ)) 1 (x 0)).im : ℝ) : ℂ) ^ 2 +
      5 * (Real.sqrt ((x 1 : ℝ) * (x 3 : ℝ) + 1) : ℂ)
  continuous_toFun := by fun_prop

/-- Defining equation for `nfmtF1`. -/
theorem nfmtF1_def (x : MixedDomain nfmtSig1) :
    nfmtF1 x = Complex.exp (((_root_.fourier (T := (1 : ℝ)) 1 (x 0)).im * (x 1 : ℝ) : ℝ) : ℂ) +
        (Real.cos (Real.pi * (x 2 : ℝ)) : ℂ) * ((x 3 : ℝ) : ℂ) ^ 2 +
        (1 / 10 : ℂ) * (((_root_.fourier (T := (1 : ℝ)) 1 (x 0)).im : ℝ) : ℂ) ^ 2 +
        5 * (Real.sqrt ((x 1 : ℝ) * (x 3 : ℝ) + 1) : ℂ) := rfl

@[simp, grind =] theorem nfmtF1_apply (x : MixedDomain nfmtSig1) :
    nfmtF1 x = Complex.exp (((_root_.fourier (T := (1 : ℝ)) 1 (x 0)).im * (x 1 : ℝ) : ℝ) : ℂ) +
        (Real.cos (Real.pi * (x 2 : ℝ)) : ℂ) * ((x 3 : ℝ) : ℂ) ^ 2 +
        (1 / 10 : ℂ) * (((_root_.fourier (T := (1 : ℝ)) 1 (x 0)).im : ℝ) : ℂ) ^ 2 +
        5 * (Real.sqrt ((x 1 : ℝ) * (x 3 : ℝ) + 1) : ℂ) := nfmtF1_def x

/-- Evaluation of `nfmtF1` on the unit cube `Fin 4 → unitInterval`. -/
theorem nfmtF1_eq_on_cube (x : Fin 4 → unitInterval) :
    nfmtF1 (cubeToMixedDomain1 x) =
      Complex.exp ((Real.sin (2 * Real.pi * (x 0 : ℝ)) * (x 1 : ℝ) : ℝ) : ℂ) +
        (Real.cos (Real.pi * (x 2 : ℝ)) : ℂ) * ((x 3 : ℝ) : ℂ) ^ 2 +
        (1 / 10 : ℂ) * (Real.sin (2 * Real.pi * (x 0 : ℝ)) : ℂ) ^ 2 +
        5 * (Real.sqrt ((x 1 : ℝ) * (x 3 : ℝ) + 1) : ℂ) := by
  rw [nfmtF1_apply, cubeToMixedDomain1_zero, cubeToMixedDomain1_one, cubeToMixedDomain1_two,
    cubeToMixedDomain1_three, fourier_one_coe_im]

/-- Boundary periodicity of `nfmtF1` in the first coordinate (`0 ↔ 1`). -/
theorem nfmtF1_periodic_dim0 (x : Fin 4 → unitInterval) :
    nfmtF1 (cubeToMixedDomain1 (Function.update x 0 0)) =
      nfmtF1 (cubeToMixedDomain1 (Function.update x 0 1)) := by
  have h01 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by simp
  simp [nfmtF1_apply, h01]

/-- `L²(mixedMeasure nfmtSig1)` class of `nfmtF1`. -/
def nfmtF1Lp : Lp ℂ 2 (mixedMeasure nfmtSig1) :=
  ContinuousMap.toLp 2 (mixedMeasure nfmtSig1) ℂ nfmtF1
/-- Defining equation for `nfmtF1Lp`. -/
theorem nfmtF1Lp_def : nfmtF1Lp = ContinuousMap.toLp 2 (mixedMeasure nfmtSig1) ℂ nfmtF1 := by
  unfold nfmtF1Lp; rfl

/-- All ANOVA terms of `nfmtF1Lp` outside `{∅, {0}, {1}, {2}, {3}, {0, 1}, {2, 3}, {1, 3}}`
vanish identically (in particular all 3- and 4-way interactions and `{0, 2}, {0, 3}, {1, 2}`). -/
theorem anovaTerm_nfmtF1Lp_eq_zero {u : Finset (Fin 4)}
    (hu : u ∉ ({∅, {0}, {1}, {2}, {3}, {0, 1}, {2, 3}, {1, 3}} : Finset (Finset (Fin 4)))) :
    anovaTerm (fun j ↦ (nfmtSig1 j).measure) (fun j ↦ (nfmtSig1 j).hilbertBasis) u nfmtF1Lp =
      0 := by
  let t1 : C(MixedDomain nfmtSig1, ℂ) := ⟨fun x ↦ Complex.exp
    (((_root_.fourier (T := (1 : ℝ)) 1 (x 0)).im * (x 1 : ℝ) : ℝ) : ℂ), by fun_prop⟩
  let t2 : C(MixedDomain nfmtSig1, ℂ) :=
    ⟨fun x ↦ (Real.cos (Real.pi * (x 2 : ℝ)) : ℂ) * ((x 3 : ℝ) : ℂ) ^ 2, by fun_prop⟩
  let t3 : C(MixedDomain nfmtSig1, ℂ) := ⟨fun x ↦
    (1 / 10 : ℂ) * (((_root_.fourier (T := (1 : ℝ)) 1 (x 0)).im : ℝ) : ℂ) ^ 2, by fun_prop⟩
  let t4 : C(MixedDomain nfmtSig1, ℂ) :=
    ⟨fun x ↦ 5 * (Real.sqrt ((x 1 : ℝ) * (x 3 : ℝ) + 1) : ℂ), by fun_prop⟩
  have hf1 : nfmtF1 = t1 + t2 + t3 + t4 := by ext x; simp [nfmtF1_apply, t1, t2, t3, t4]
  have hsub_all : ∀ v : Finset (Fin 4),
      v ∉ ({∅, {0}, {1}, {2}, {3}, {0, 1}, {2, 3}, {1, 3}} : Finset (Finset (Fin 4))) →
        ¬ v ⊆ ({0, 1} : Finset (Fin 4)) ∧ ¬ v ⊆ ({2, 3} : Finset (Fin 4)) ∧
          ¬ v ⊆ ({0} : Finset (Fin 4)) ∧ ¬ v ⊆ ({1, 3} : Finset (Fin 4)) := by decide
  have hsub := hsub_all u hu
  have hd1 : DependsOn (t1 : MixedDomain nfmtSig1 → ℂ) (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) :=
    fun _ _ h ↦ by simp [t1, h 0 (by simp), h 1 (by simp)]
  have hd2 : DependsOn (t2 : MixedDomain nfmtSig1 → ℂ) (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) :=
    fun _ _ h ↦ by simp [t2, h 2 (by simp), h 3 (by simp)]
  have hd3 : DependsOn (t3 : MixedDomain nfmtSig1 → ℂ) (({0} : Finset (Fin 4)) : Set (Fin 4)) :=
    fun _ _ h ↦ by simp [t3, h 0 (by simp)]
  have hd4 : DependsOn (t4 : MixedDomain nfmtSig1 → ℂ) (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) :=
    fun _ _ h ↦ by simp [t4, h 1 (by simp), h 3 (by simp)]
  rw [nfmtF1Lp_def, hf1, map_add, map_add, map_add, map_add, map_add, map_add,
    anovaTerm_toLp_eq_zero_of_dependsOn nfmtSig1 hd1 hsub.1,
    anovaTerm_toLp_eq_zero_of_dependsOn nfmtSig1 hd2 hsub.2.1,
    anovaTerm_toLp_eq_zero_of_dependsOn nfmtSig1 hd3 hsub.2.2.1,
    anovaTerm_toLp_eq_zero_of_dependsOn nfmtSig1 hd4 hsub.2.2.2]
  simp

end Section51

/-! ### 3. Section 5.2 & Appendix A: Synthetic Function `f_2` and 1D Basis Coefficients -/

section Section52Basis1D

/-- Mixed 4-dimensional basis signature `(\exp, \exp, \cos, \cos)^\top`. -/
@[reducible, expose] def nfmtSig2 : Fin 4 → BasisKind
  | ⟨0, _⟩ => .exp | ⟨1, _⟩ => .exp | ⟨2, _⟩ => .cos | ⟨3, _⟩ => .cos
/-- Defining equation for `nfmtSig2`. -/
theorem nfmtSig2_def : nfmtSig2 = ![.exp, .exp, .cos, .cos] := by ext i; fin_cases i <;> rfl

/-- Embedding of `[0, 1]^4` (`Fin 4 → unitInterval`) into `MixedDomain nfmtSig2`. -/
@[expose] def cubeToMixedDomain2 (x : Fin 4 → unitInterval) : MixedDomain nfmtSig2
  | ⟨0, _⟩ => ((x 0 : ℝ) : AddCircle (1 : ℝ)) | ⟨1, _⟩ => ((x 1 : ℝ) : AddCircle (1 : ℝ))
  | ⟨2, _⟩ => x 2 | ⟨3, _⟩ => x 3
/-- Defining equation for `cubeToMixedDomain2`. -/
theorem cubeToMixedDomain2_def (x : Fin 4 → unitInterval) :
    cubeToMixedDomain2 x = fun j : Fin 4 ↦ match j with
      | ⟨0, _⟩ => ((x 0 : ℝ) : AddCircle (1 : ℝ)) | ⟨1, _⟩ => ((x 1 : ℝ) : AddCircle (1 : ℝ))
      | ⟨2, _⟩ => x 2 | ⟨3, _⟩ => x 3 := by unfold cubeToMixedDomain2; rfl
@[simp] theorem cubeToMixedDomain2_zero (x : Fin 4 → unitInterval) :
    cubeToMixedDomain2 x 0 = ((x 0 : ℝ) : AddCircle (1 : ℝ)) := rfl
@[simp] theorem cubeToMixedDomain2_one (x : Fin 4 → unitInterval) :
    cubeToMixedDomain2 x 1 = ((x 1 : ℝ) : AddCircle (1 : ℝ)) := rfl
@[simp] theorem cubeToMixedDomain2_two (x : Fin 4 → unitInterval) :
    cubeToMixedDomain2 x 2 = x 2 := rfl
@[simp] theorem cubeToMixedDomain2_three (x : Fin 4 → unitInterval) :
    cubeToMixedDomain2 x 3 = x 3 := rfl

/-- Dependent 4-tuple frequency index in `MixedIndex nfmtSig2`. -/
@[expose] def mixedIndex2 (k0 k1 : ℤ) (k2 k3 : ℕ) : MixedIndex nfmtSig2
  | ⟨0, _⟩ => k0 | ⟨1, _⟩ => k1 | ⟨2, _⟩ => k2 | ⟨3, _⟩ => k3
/-- Defining equation for `mixedIndex2`. -/
theorem mixedIndex2_def (k0 k1 : ℤ) (k2 k3 : ℕ) :
    mixedIndex2 k0 k1 k2 k3 = fun j : Fin 4 ↦ match j with
      | ⟨0, _⟩ => k0 | ⟨1, _⟩ => k1 | ⟨2, _⟩ => k2 | ⟨3, _⟩ => k3 := by unfold mixedIndex2; rfl
@[simp] theorem mixedIndex2_zero (k0 k1 : ℤ) (k2 k3 : ℕ) : mixedIndex2 k0 k1 k2 k3 0 = k0 := rfl
@[simp] theorem mixedIndex2_one (k0 k1 : ℤ) (k2 k3 : ℕ) : mixedIndex2 k0 k1 k2 k3 1 = k1 := rfl
@[simp] theorem mixedIndex2_two (k0 k1 : ℤ) (k2 k3 : ℕ) : mixedIndex2 k0 k1 k2 k3 2 = k2 := rfl
@[simp] theorem mixedIndex2_three (k0 k1 : ℤ) (k2 k3 : ℕ) : mixedIndex2 k0 k1 k2 k3 3 = k3 := rfl

private lemma liftIco_one_zero_coe_of_mem_Icc {f : ℝ → ℂ} (hf : f 0 = f 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    AddCircle.liftIco (1 : ℝ) 0 f (t : AddCircle (1 : ℝ)) = f t := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · have h10 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by simp
    rw [h10, AddCircle.liftIco_zero_coe_apply (Set.left_mem_Ico.mpr zero_lt_one), hf]
  · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, ht1⟩

/-- Synthetic 4-dimensional test function `f_2` on `MixedDomain nfmtSig2`. -/
@[expose]
def nfmtF2 : C(MixedDomain nfmtSig2, ℂ) where
  toFun x :=
    AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ ((2 * t - 1 : ℝ) : ℂ) ^ 2) (x 0) * ((x 2 : ℝ) : ℂ) +
      10 * (((_root_.fourier (T := (1 : ℝ)) 1 (x 0)).im : ℝ) : ℂ) *
        AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ ((t - 1 / 2 : ℝ) : ℂ) ^ 2) (x 1) +
      Complex.exp ((x 2 : ℝ) : ℂ)
  continuous_toFun := by
    have := AddCircle.liftIco_zero_continuous (p := (1 : ℝ))
      (f := fun t : ℝ ↦ ((2 * t - 1 : ℝ) : ℂ) ^ 2) (by norm_num) (by fun_prop)
    have := AddCircle.liftIco_zero_continuous (p := (1 : ℝ))
      (f := fun t : ℝ ↦ ((t - 1 / 2 : ℝ) : ℂ) ^ 2) (by norm_num) (by fun_prop)
    fun_prop

/-- Defining equation for `nfmtF2`. -/
theorem nfmtF2_def (x : MixedDomain nfmtSig2) :
    nfmtF2 x = AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ ((2 * t - 1 : ℝ) : ℂ) ^ 2) (x 0) *
          ((x 2 : ℝ) : ℂ) + 10 * (((_root_.fourier (T := (1 : ℝ)) 1 (x 0)).im : ℝ) : ℂ) *
          AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ ((t - 1 / 2 : ℝ) : ℂ) ^ 2) (x 1) +
        Complex.exp ((x 2 : ℝ) : ℂ) := rfl

@[simp, grind =] theorem nfmtF2_apply (x : MixedDomain nfmtSig2) :
    nfmtF2 x = AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ ((2 * t - 1 : ℝ) : ℂ) ^ 2) (x 0) *
          ((x 2 : ℝ) : ℂ) + 10 * (((_root_.fourier (T := (1 : ℝ)) 1 (x 0)).im : ℝ) : ℂ) *
          AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ ((t - 1 / 2 : ℝ) : ℂ) ^ 2) (x 1) +
        Complex.exp ((x 2 : ℝ) : ℂ) := nfmtF2_def x

/-- Evaluation of `nfmtF2` on the unit cube `Fin 4 → unitInterval`. -/
theorem nfmtF2_eq_on_cube (x : Fin 4 → unitInterval) :
    nfmtF2 (cubeToMixedDomain2 x) =
      ((2 * (x 0 : ℝ) - 1 : ℝ) : ℂ) ^ 2 * ((x 2 : ℝ) : ℂ) +
        10 * (Real.sin (2 * Real.pi * (x 0 : ℝ)) : ℂ) * (((x 1 : ℝ) - 1 / 2 : ℝ) : ℂ) ^ 2 +
        Complex.exp ((x 2 : ℝ) : ℂ) := by
  rw [nfmtF2_apply, cubeToMixedDomain2_zero, cubeToMixedDomain2_one, cubeToMixedDomain2_two,
    fourier_one_coe_im, liftIco_one_zero_coe_of_mem_Icc (by norm_num) (x 0).2,
    liftIco_one_zero_coe_of_mem_Icc (by norm_num) (x 1).2]

/-- Boundary periodicity of `nfmtF2` in the first coordinate (`0 ↔ 1`). -/
theorem nfmtF2_periodic_dim0 (x : Fin 4 → unitInterval) :
    nfmtF2 (cubeToMixedDomain2 (Function.update x 0 0)) =
      nfmtF2 (cubeToMixedDomain2 (Function.update x 0 1)) := by
  have h01 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by simp
  simp [nfmtF2_apply, h01]

/-- Boundary periodicity of `nfmtF2` in the second coordinate (`0 ↔ 1`). -/
theorem nfmtF2_periodic_dim1 (x : Fin 4 → unitInterval) :
    nfmtF2 (cubeToMixedDomain2 (Function.update x 1 0)) =
      nfmtF2 (cubeToMixedDomain2 (Function.update x 1 1)) := by
  have h01 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by simp
  simp [nfmtF2_apply, h01]

/-- `nfmtF2` depends pointwise only on coordinates `{0, 1, 2}` (independent of `x 3`). -/
theorem dependsOn_nfmtF2 :
    DependsOn (nfmtF2 : MixedDomain nfmtSig2 → ℂ) ({0, 1, 2} : Set (Fin 4)) := fun _ _ hxy ↦ by
  simp only [nfmtF2_apply]; rw [hxy 0 (by simp), hxy 1 (by simp), hxy 2 (by simp)]

/-- `L²(mixedMeasure nfmtSig2)` class of `nfmtF2`. -/
def nfmtF2Lp : Lp ℂ 2 (mixedMeasure nfmtSig2) :=
  ContinuousMap.toLp 2 (mixedMeasure nfmtSig2) ℂ nfmtF2
/-- Defining equation for `nfmtF2Lp`. -/
theorem nfmtF2Lp_def : nfmtF2Lp = ContinuousMap.toLp 2 (mixedMeasure nfmtSig2) ℂ nfmtF2 := by
  unfold nfmtF2Lp; rfl

private lemma memLp_liftIco_one_zero {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp (AddCircle.liftIco (1 : ℝ) 0 f) 2 BasisKind.exp.measure := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hmeas : Measurable (AddCircle.liftIco (1 : ℝ) 0 f) := by
    change Measurable (f ∘ Subtype.val ∘ AddCircle.measurableEquivIco (1 : ℝ) 0)
    exact hf.measurable.comp
      (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hf.continuousOn
  refine MemLp.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun x ↦ ?_)
  have hx := (AddCircle.equivIco (1 : ℝ) 0 x).2; exact hM _ ⟨hx.1, by linarith [hx.2]⟩

private lemma exp_repr_liftIco_eq_fourierCoeffOn {f : ℝ → ℂ}
    (hf : MemLp (AddCircle.liftIco (1 : ℝ) 0 f) 2 BasisKind.exp.measure) (k : ℤ) :
    BasisKind.exp.hilbertBasis.repr (hf.toLp (AddCircle.liftIco (1 : ℝ) 0 f)) k =
      _root_.fourierCoeffOn zero_lt_one f k := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  rw [BasisKind.hilbertBasis_exp, _root_.fourierBasis_repr,
    _root_.fourierCoeff_congr_ae hf.coeFn_toLp]
  simpa using _root_.fourierCoeff_liftIco_eq (T := (1 : ℝ)) (a := 0) f k

private lemma exp_repr_liftIco_zero {f : ℝ → ℂ}
    (hf : MemLp (AddCircle.liftIco (1 : ℝ) 0 f) 2 BasisKind.exp.measure) :
    BasisKind.exp.hilbertBasis.repr (hf.toLp (AddCircle.liftIco (1 : ℝ) 0 f)) 0 =
      ∫ t in (0 : ℝ)..1, f t := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  rw [exp_repr_liftIco_eq_fourierCoeffOn, _root_.fourierCoeffOn_eq_integral]; simp

private lemma fourierCoeffOn_const_of_ne_zero (c : ℂ) {k : ℤ} (hk : k ≠ 0) :
    _root_.fourierCoeffOn zero_lt_one (fun _ ↦ c) k = 0 := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have h := _root_.fourierCoeff_liftIco_eq (T := (1 : ℝ)) (a := 0) (fun _ ↦ c) k
  rw [show AddCircle.liftIco (1 : ℝ) 0 (fun _ ↦ c) = fun _ ↦ c from rfl,
    _root_.fourierCoeff_const] at h; simpa [Pi.single_apply, hk] using h.symm

/-- Constant 1D function `g^{\exp}_1(x) = 1` in `L²(BasisKind.exp.measure)`. -/
def gExp1 : Lp ℂ 2 BasisKind.exp.measure := ContinuousMap.toLp 2 BasisKind.exp.measure ℂ 1
/-- Defining equation for `gExp1`. -/
theorem gExp1_def : gExp1 = ContinuousMap.toLp 2 BasisKind.exp.measure ℂ 1 := by unfold gExp1; rfl

/-- Linear 1D function `g^{\exp}_2(x) = x` on `[0, 1)` in `L²(BasisKind.exp.measure)`. -/
def gExp2 : Lp ℂ 2 BasisKind.exp.measure :=
  (memLp_liftIco_one_zero (f := fun t : ℝ ↦ (t : ℂ)) (by fun_prop)).toLp _
/-- Defining equation for `gExp2`. -/
theorem gExp2_def
    (h : MemLp (AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ (t : ℂ))) 2 BasisKind.exp.measure) :
    gExp2 = h.toLp _ := by unfold gExp2; rfl

/-- Quadratic 1D function `g^{\exp}_3(x) = x^2` on `[0, 1)` in `L²(BasisKind.exp.measure)`. -/
def gExp3 : Lp ℂ 2 BasisKind.exp.measure :=
  (memLp_liftIco_one_zero (f := fun t : ℝ ↦ ((t : ℂ) ^ 2)) (by fun_prop)).toLp _
/-- Defining equation for `gExp3`. -/
theorem gExp3_def (h : MemLp (AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ ((t : ℂ) ^ 2))) 2
    BasisKind.exp.measure) : gExp3 = h.toLp _ := by unfold gExp3; rfl

/-- Sine 1D function `g^{\exp}_4(x) = \sin(2\pi x)` in `L²(BasisKind.exp.measure)`. -/
def gExp4 : Lp ℂ 2 BasisKind.exp.measure := ContinuousMap.toLp 2 BasisKind.exp.measure ℂ
  { toFun := fun x ↦ ((_root_.fourier (T := (1 : ℝ)) 1 x).im : ℂ), continuous_toFun := by fun_prop }
/-- Defining equation for `gExp4`. -/
theorem gExp4_def : gExp4 = ContinuousMap.toLp 2 BasisKind.exp.measure ℂ
    { toFun := fun x ↦ ((_root_.fourier (T := (1 : ℝ)) 1 x).im : ℂ)
      continuous_toFun := by fun_prop } := by unfold gExp4; rfl

/-- Constant 1D function `g^{\cos}_1(x) = 1` in `L²(BasisKind.cos.measure)`. -/
def gCos1 : Lp ℂ 2 BasisKind.cos.measure := ContinuousMap.toLp 2 BasisKind.cos.measure ℂ 1
/-- Defining equation for `gCos1`. -/
theorem gCos1_def : gCos1 = ContinuousMap.toLp 2 BasisKind.cos.measure ℂ 1 := by unfold gCos1; rfl

/-- Linear 1D function `g^{\cos}_2(x) = x` in `L²(BasisKind.cos.measure)`. -/
def gCos2 : Lp ℂ 2 BasisKind.cos.measure := ContinuousMap.toLp 2 BasisKind.cos.measure ℂ
  { toFun := fun x ↦ ((x : ℝ) : ℂ), continuous_toFun := by fun_prop }
/-- Defining equation for `gCos2`. -/
theorem gCos2_def : gCos2 = ContinuousMap.toLp 2 BasisKind.cos.measure ℂ
    { toFun := fun x ↦ ((x : ℝ) : ℂ), continuous_toFun := by fun_prop } := by unfold gCos2; rfl

/-- Exponential 1D function `g^{\cos}_3(x) = \exp(x)` in `L²(BasisKind.cos.measure)`. -/
def gCos3 : Lp ℂ 2 BasisKind.cos.measure := ContinuousMap.toLp 2 BasisKind.cos.measure ℂ
  { toFun := fun x ↦ (Real.exp (x : ℝ) : ℂ), continuous_toFun := by fun_prop }
/-- Defining equation for `gCos3`. -/
theorem gCos3_def : gCos3 = ContinuousMap.toLp 2 BasisKind.cos.measure ℂ
    { toFun := fun x ↦ (Real.exp (x : ℝ) : ℂ), continuous_toFun := by fun_prop } := by
  unfold gCos3; rfl

/-- Fourier coefficients of `g^{\exp}_1(x) = 1`. -/
theorem repr_gExp1 (k : ℤ) : BasisKind.exp.hilbertBasis.repr gExp1 k = if k = 0 then 1 else 0 := by
  have hg : gExp1 = BasisKind.exp.hilbertBasis 0 := by
    rw [gExp1_def, BasisKind.hilbertBasis_eq_toLp, BasisKind.modeFun_zero]
  rw [hg, ← basisCoeff_apply, basisCoeff_basis]; simp [eq_comm]

/-- Zeroth Fourier coefficient of `g^{\exp}_2(x) = x`. -/
theorem repr_gExp2_zero : BasisKind.exp.hilbertBasis.repr gExp2 0 = (1 / 2 : ℂ) := by
  rw [gExp2_def (memLp_liftIco_one_zero (by fun_prop)), exp_repr_liftIco_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t : ℝ ↦ (t : ℂ))
      (fun t _ ↦ (((Complex.ofRealCLM.hasDerivAt).pow 2).div_const 2).congr_deriv (by simp))
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num

/-- Nonzero Fourier coefficients of `g^{\exp}_2(x) = x`. -/
theorem repr_gExp2_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    BasisKind.exp.hilbertBasis.repr gExp2 k = (1 / (2 * (Real.pi : ℂ) * (k : ℂ))) * Complex.I := by
  rw [gExp2_def (memLp_liftIco_one_zero (by fun_prop)), exp_repr_liftIco_eq_fourierCoeffOn,
    _root_.fourierCoeffOn_of_hasDerivAt zero_lt_one hk (f := fun t : ℝ ↦ (t : ℂ))
      (f' := fun _ ↦ (1 : ℂ)) (fun t _ ↦ Complex.ofRealCLM.hasDerivAt)
      (Continuous.intervalIntegrable continuous_const 0 1), fourierCoeffOn_const_of_ne_zero 1 hk,
    show _root_.fourier (T := (1 - 0 : ℝ)) (-k) ((0 : ℝ) : AddCircle (1 - 0 : ℝ)) = 1 by
      rw [_root_.fourier_coe_apply, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero],
    Complex.ofReal_one, Complex.ofReal_zero]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Int.cast_ne_zero.mpr hk]
  rw [Complex.I_sq]; ring

/-- Zeroth Fourier coefficient of `g^{\exp}_3(x) = x^2`. -/
theorem repr_gExp3_zero : BasisKind.exp.hilbertBasis.repr gExp3 0 = (1 / 3 : ℂ) := by
  rw [gExp3_def (memLp_liftIco_one_zero (by fun_prop)), exp_repr_liftIco_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t : ℝ ↦ (t : ℂ) ^ 2)
      (fun t _ ↦ (((Complex.ofRealCLM.hasDerivAt).pow 3).div_const 3).congr_deriv (by simp))
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num

/-- Nonzero Fourier coefficients of `g^{\exp}_3(x) = x^2`. -/
theorem repr_gExp3_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    BasisKind.exp.hilbertBasis.repr gExp3 k =
      1 / (2 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) +
        (1 / (2 * (Real.pi : ℂ) * (k : ℂ))) * Complex.I := by
  rw [gExp3_def (memLp_liftIco_one_zero (by fun_prop)), exp_repr_liftIco_eq_fourierCoeffOn,
    _root_.fourierCoeffOn_of_hasDerivAt zero_lt_one hk (f := fun t : ℝ ↦ (t : ℂ) ^ 2)
      (f' := fun t : ℝ ↦ 2 * (t : ℂ))
      (fun t _ ↦ ((Complex.ofRealCLM.hasDerivAt).pow 2).congr_deriv (by simp))
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hconst : _root_.fourierCoeffOn zero_lt_one (fun t : ℝ ↦ 2 * (t : ℂ)) k =
      2 * (1 / (2 * (Real.pi : ℂ) * (k : ℂ))) * Complex.I := by
    rw [_root_.fourierCoeffOn.const_mul]
    have hfg2 := repr_gExp2_of_ne_zero hk
    rw [gExp2_def (memLp_liftIco_one_zero (by fun_prop)),
      exp_repr_liftIco_eq_fourierCoeffOn] at hfg2
    rw [hfg2]; ring
  rw [hconst, show _root_.fourier (T := (1 - 0 : ℝ)) (-k) ((0 : ℝ) : AddCircle (1 - 0 : ℝ)) = 1 by
      rw [_root_.fourier_coe_apply, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero],
    Complex.ofReal_one, Complex.ofReal_zero]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Int.cast_ne_zero.mpr hk]
  ring_nf; rw [Complex.I_sq]; ring

private lemma gExp4_eq_basis_combo :
    gExp4 = (-(Complex.I / 2)) • BasisKind.exp.hilbertBasis 1 +
      (Complex.I / 2) • BasisKind.exp.hilbertBasis (-1) := by
  rw [gExp4_def, BasisKind.hilbertBasis_eq_toLp, BasisKind.hilbertBasis_eq_toLp,
    ← map_smul, ← map_smul, ← map_add]
  congr 1; ext x
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    BasisKind.modeFun_exp, ContinuousMap.coe_mk]
  rw [show ((_root_.fourier (T := (1 : ℝ)) 1 x).im : ℂ) =
    -(Complex.I / 2) * _root_.fourier (T := (1 : ℝ)) 1 x +
      (Complex.I / 2) * star (_root_.fourier (T := (1 : ℝ)) 1 x) by
    apply Complex.ext <;> simp; ring, _root_.fourier_neg]; rfl

/-- Fourier coefficients of `g^{\exp}_4(x) = \sin(2\pi x)`. -/
theorem repr_gExp4 (k : ℤ) :
    BasisKind.exp.hilbertBasis.repr gExp4 k =
      if k = 1 then -(Complex.I / 2) else if k = -1 then Complex.I / 2 else 0 := by
  rw [gExp4_eq_basis_combo, map_add, map_smul, map_smul, lp.coeFn_add, lp.coeFn_smul,
    lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  simp_rw [← basisCoeff_apply, basisCoeff_basis]
  by_cases h1 : k = 1
  · subst h1; simp
  · by_cases hm1 : k = -1
    · subst hm1; simp
    · simp [h1, hm1, Ne.symm h1, Ne.symm hm1]

/-- Half-period cosine coefficients of `g^{\cos}_1(x) = 1`. -/
theorem repr_gCos1 (k : ℕ) : BasisKind.cos.hilbertBasis.repr gCos1 k = if k = 0 then 1 else 0 := by
  have hg : gCos1 = BasisKind.cos.hilbertBasis 0 := by
    rw [gCos1_def, BasisKind.hilbertBasis_eq_toLp, BasisKind.modeFun_zero]
  rw [hg, ← basisCoeff_apply, basisCoeff_basis]; simp [eq_comm]

private lemma cos_repr_toLp_of_real (g : ℝ → ℝ) (hg : Continuous g) (k : ℕ) :
    BasisKind.cos.hilbertBasis.repr (ContinuousMap.toLp 2 BasisKind.cos.measure ℂ
      { toFun := fun x : unitInterval ↦ (g x : ℂ), continuous_toFun := by fun_prop }) k =
      if k = 0 then ((∫ t in (0 : ℝ)..1, g t : ℝ) : ℂ)
      else ((Real.sqrt 2 * ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * k * t) * g t : ℝ) : ℂ) := by
  rw [BasisKind.hilbertBasis_repr_eq_integral]
  have h1 : ∫ x, star (BasisKind.cos.modeFun k x) * (ContinuousMap.toLp 2 BasisKind.cos.measure ℂ
          { toFun := fun y : unitInterval ↦ (g y : ℂ), continuous_toFun := by fun_prop }) x
        ∂BasisKind.cos.measure = ∫ x : unitInterval, (if k = 0 then (g (x : ℝ) : ℂ) else
          ((Real.sqrt 2 * Real.cos (Real.pi * k * x) * g x : ℝ) : ℂ))
        ∂unitInterval.unitUniformMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) BasisKind.cos.measure
      { toFun := fun y : unitInterval ↦ (g y : ℂ), continuous_toFun := by fun_prop }] with x hx
    rw [hx, BasisKind.modeFun_cos]
    by_cases hk : k = 0
    · simp [hk, unitInterval.unitCosineFun_zero]
    · simp only [hk, ↓reduceIte]; rw [unitInterval.unitCosineFun_of_ne_zero hk, Complex.star_def,
        Complex.conj_ofReal, ContinuousMap.coe_mk, ← Complex.ofReal_mul]
  rw [h1, unitInterval.integral_unitUniformMeasure]
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]
    rw [show ∫ t in (0 : ℝ)..1, (g (Set.projIcc 0 1 zero_le_one t : unitInterval) : ℂ) =
      ∫ t in (0 : ℝ)..1, (g t : ℂ) from intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; rw [Set.projIcc_of_mem zero_le_one ht],
      intervalIntegral.integral_ofReal]
  · simp only [hk, ↓reduceIte]
    rw [show ∫ t in (0 : ℝ)..1, ((Real.sqrt 2 *
          Real.cos (Real.pi * k * (Set.projIcc 0 1 zero_le_one t : unitInterval)) *
          g (Set.projIcc 0 1 zero_le_one t : unitInterval) : ℝ) : ℂ) =
        ∫ t in (0 : ℝ)..1, ((Real.sqrt 2 * (Real.cos (Real.pi * k * t) * g t) : ℝ) : ℂ) from
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; rw [Set.projIcc_of_mem zero_le_one ht]; congr 1; ring,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]

/-- Zeroth half-period cosine coefficient of `g^{\cos}_2(x) = x`. -/
theorem repr_gCos2_zero : BasisKind.cos.hilbertBasis.repr gCos2 0 = (1 / 2 : ℂ) := by
  rw [gCos2_def, cos_repr_toLp_of_real (fun t : ℝ ↦ t) continuous_id 0]; simp only [↓reduceIte]
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦
    (((hasDerivAt_id t).pow 2).div_const 2).congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num

/-- Nonzero half-period cosine coefficients of `g^{\cos}_2(x) = x`. -/
theorem repr_gCos2_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    BasisKind.cos.hilbertBasis.repr gCos2 k =
      (Real.sqrt 2 : ℂ) * (((-1 : ℂ) ^ k - 1) / ((Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2)) := by
  rw [gCos2_def, cos_repr_toLp_of_real (fun t : ℝ ↦ t) continuous_id k,
    ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  let a : ℝ := Real.pi * k
  have ha : a ≠ 0 := mul_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr hk)
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s * Real.sin (a * s) / a +
      Real.cos (a * s) / a ^ 2) (Real.cos (a * t) * t) t := fun t _ ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    refine ((((hasDerivAt_id t).mul ((Real.hasDerivAt_sin (a * t)).comp t harg)).div_const a).add
      (((Real.hasDerivAt_cos (a * t)).comp t harg).div_const (a ^ 2))).congr_deriv ?_
    dsimp only [Function.comp_def, id]; field_simp [ha]; ring
  have hval : ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * k * t) * t =
      ((-1 : ℝ) ^ k - 1) / (Real.pi ^ 2 * (k : ℝ) ^ 2) := by
    change ∫ t in (0 : ℝ)..1, Real.cos (a * t) * t = _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp only [mul_one, mul_zero, Real.sin_zero, Real.cos_zero, zero_div, zero_add,
      show Real.sin a = 0 from by dsimp [a]; rw [mul_comm]; exact Real.sin_nat_mul_pi k,
      show Real.cos a = (-1 : ℝ) ^ k from by dsimp [a]; rw [mul_comm]; exact Real.cos_nat_mul_pi k]
    dsimp [a]; field_simp [ha]
  rw [hval]; push_cast; ring

/-- Zeroth half-period cosine coefficient of `g^{\cos}_3(x) = \exp(x)`. -/
theorem repr_gCos3_zero : BasisKind.cos.hilbertBasis.repr gCos3 0 = (Real.exp 1 : ℂ) - 1 := by
  rw [gCos3_def, cos_repr_toLp_of_real Real.exp Real.continuous_exp 0]; simp only [↓reduceIte]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_exp t)
    (Real.continuous_exp.intervalIntegrable 0 1), Real.exp_zero]; push_cast; rfl

/-- Nonzero half-period cosine coefficients of `g^{\cos}_3(x) = \exp(x)`. -/
theorem repr_gCos3_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    BasisKind.cos.hilbertBasis.repr gCos3 k = (Real.sqrt 2 : ℂ) *
      (((-1 : ℂ) ^ k * Real.exp 1 - 1) / ((Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2 + 1)) := by
  rw [gCos3_def, cos_repr_toLp_of_real Real.exp Real.continuous_exp k,
    ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  let a : ℝ := Real.pi * k
  have hden : a ^ 2 + 1 ≠ 0 := by positivity
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ Real.exp s *
      (Real.cos (a * s) + a * Real.sin (a * s)) / (a ^ 2 + 1)) (Real.cos (a * t) * Real.exp t) t :=
    fun t _ ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
      refine (((Real.hasDerivAt_exp t).mul (((Real.hasDerivAt_cos (a * t)).comp t harg).add
        (((Real.hasDerivAt_sin (a * t)).comp t harg).const_mul a))).div_const
        (a ^ 2 + 1)).congr_deriv ?_
      dsimp only [Pi.add_apply, Function.comp_def]; field_simp [hden]; ring
  have hval : ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * k * t) * Real.exp t =
      ((-1 : ℝ) ^ k * Real.exp 1 - 1) / (Real.pi ^ 2 * (k : ℝ) ^ 2 + 1) := by
    change ∫ t in (0 : ℝ)..1, Real.cos (a * t) * Real.exp t = _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp only [mul_one, mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero,
      show Real.sin a = 0 from by dsimp [a]; rw [mul_comm]; exact Real.sin_nat_mul_pi k,
      show Real.cos a = (-1 : ℝ) ^ k from by dsimp [a]; rw [mul_comm]; exact Real.cos_nat_mul_pi k]
    dsimp [a]; ring_nf
  rw [hval]; push_cast; ring

end Section52Basis1D

end Papers.arxiv_2306_09174

end
