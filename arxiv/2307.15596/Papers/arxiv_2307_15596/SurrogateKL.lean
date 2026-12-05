module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris Mordukhovich, Vo
   Thanh Phat, Dat Ba Tran, "Inexact proximal methods for weakly convex functions",
   arXiv:2307.15596, https://arxiv.org/abs/2307.15596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15596/README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2307_15596.Defs

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.DefinableMap
import PaperLib.Analysis.AnalyticOMinimality.GabrielovSubanalytic
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PowerValuation
import PaperLib.Optimization.VariationalAnalysis.OMinimalKL
import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2307_15596.OMinimalKL
import Papers.arxiv_2307_15596.Preliminaries
import Papers.arxiv_2307_15596.TameClosure

/-!
# Section 3.3 (Part 3): KL Property of the Forward-Backward Surrogate (`Remark 3.23`)

Formalization of `Remark 3.23` (`\label{remark KL}`, `main.tex:1296-1306`) of
`arXiv:2307.15596v1` ("Inexact Proximal Methods for Weakly Convex Functions" by Pham Duy Khanh,
Boris S. Mordukhovich, Vo Thanh Phat, and Dat Ba Tran), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `piSnocEquiv`, `piSnocEquiv_def`, `piSnocEquiv_apply`, `piSnocEquiv_symm_apply`: canonical
  coordinate isomorphism `(Fin (n + 1) → ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ)`.
- `contDiffAt_forwardBackwardSurrogate_of_weaklyConvex`: `C¹`-regularity of the real-valued
  surrogate `(forwardBackwardSurrogate f g L ϱ lam ·).toReal` and nonemptiness of its limiting
  subdifferential when `f` is `C²` and `g` is `ϱ`-weakly convex with `ϱ * lam < 1`.
- `remark_kl_surrogate_semialgebraic` (`Remark 3.23(ii)`): semialgebraicity and power-law KL
  property for `forwardBackwardSurrogate` when `f` is `C¹` semialgebraic and `g` is semialgebraic.
- `remark_kl_surrogate_semialgebraic_of_contDiff_two` (`Remark 3.23(ii)`, `C²` specialization):
  power-law KL property and `HasKLPropertyAt` for `forwardBackwardSurrogate` when `f` is `C²`
  semialgebraic and `g` is `ϱ`-weakly convex and semialgebraic.
- `remark_kl_surrogate_analytic_semialgebraic` (`Remark 3.23(i)`): power-law KL property and
  `HasKLPropertyAt` for `forwardBackwardSurrogate` when `f` is real-analytic at `xBar` and `g`
  is `ϱ`-weakly convex and semialgebraic.
-/

public section

namespace Papers.arxiv_2307_15596

open Filter Set Real.OMinimalStructure
open scoped Topology ENNReal InnerProductSpace NNReal

section RemarkKL

/-- Canonical continuous linear equivalence `(Fin (n + 1) → ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin n)
× ℝ)` pairing spatial coordinates with the tolerance coordinate `ε`. -/
noncomputable def piSnocEquiv {n : ℕ} :
    (Fin (n + 1) → ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) where
  toFun z := ((EuclideanSpace.equiv (Fin n) ℝ).symm (Fin.init z), z (Fin.last n))
  invFun p := Fin.snoc (EuclideanSpace.equiv (Fin n) ℝ p.1) p.2
  left_inv z := by ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [Fin.init]
  right_inv p := by ext <;> simp
  map_add' z w := by ext <;> simp [Fin.init]
  map_smul' c z := by ext <;> simp [Fin.init]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine continuous_pi fun k ↦ Fin.lastCases (by simpa using continuous_snd) (fun i ↦ ?_) k
    exact ((PiLp.continuous_apply 2 _ i).comp continuous_fst).congr fun p ↦ by
      rw [Fin.snoc_castSucc]; rfl

/-- Definitional unfolding of `piSnocEquiv`. -/
theorem piSnocEquiv_def {n : ℕ} :
    (piSnocEquiv (n := n) : (Fin (n + 1) → ℝ) → (EuclideanSpace ℝ (Fin n) × ℝ)) =
      fun z ↦ ((EuclideanSpace.equiv (Fin n) ℝ).symm (Fin.init z), z (Fin.last n)) := by rfl

/-- Evaluation formula for `piSnocEquiv`. -/
@[simp, grind =]
theorem piSnocEquiv_apply {n : ℕ} (z : Fin (n + 1) → ℝ) :
    piSnocEquiv z = ((EuclideanSpace.equiv (Fin n) ℝ).symm (Fin.init z), z (Fin.last n)) := by rfl

/-- Inverse evaluation formula for `piSnocEquiv`. -/
@[simp, grind =]
theorem piSnocEquiv_symm_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    piSnocEquiv.symm p = Fin.snoc (EuclideanSpace.equiv (Fin n) ℝ p.1) p.2 := by rfl

private lemma isDefinableEReal_comp_definableMap {D : Real.OMinimalStructure} {p m : ℕ}
    {Ψ : (Fin m → ℝ) → EReal} {F : (Fin p → ℝ) → (Fin m → ℝ)}
    (hΨ : VariationalAnalysis.IsDefinableEReal D Ψ) (hF : D.IsDefinableMap Set.univ F) :
    VariationalAnalysis.IsDefinableEReal D (Ψ ∘ F) := by
  refine ⟨fun x ↦ hΨ.1 (F x), ?_⟩
  let G : (Fin (p + 1) → ℝ) → (Fin (m + 1) → ℝ) :=
    fun z ↦ Fin.snoc (F (Fin.init z)) (z (Fin.last p))
  have hinit : D.IsDefinableMap Set.univ (Fin.init : (Fin (p + 1) → ℝ) → (Fin p → ℝ)) :=
    ⟨IsDefinable.univ D _, fun i ↦ IsDefinableFun.proj (IsDefinable.univ D _) i.castSucc⟩
  have hFinit := hF.comp hinit (fun _ _ ↦ trivial)
  have hG : D.IsDefinableMap Set.univ G := ⟨IsDefinable.univ D _, fun k ↦ Fin.lastCases
    ((IsDefinableFun.proj (IsDefinable.univ D _) (Fin.last p)).congr fun z _ ↦ by simp [G])
    (fun j ↦ (hFinit.2 j).congr fun z _ ↦ by simp [G]) k⟩
  exact (IsDefinable.preimage_map hG hΨ.2).of_eq (Set.ext fun z ↦ by simp [G])

private lemma limitingSubdiff_subset_of_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ₁ φ₂ : E → EReal} {x : E} (h : φ₁ =ᶠ[𝓝 x] φ₂) :
    VariationalAnalysis.limitingSubdiff φ₁ x ⊆ VariationalAnalysis.limitingSubdiff φ₂ x := by
  have hf_nhds : ∀ᶠ y in 𝓝 x, VariationalAnalysis.frechetSubdiff φ₁ y =
      VariationalAnalysis.frechetSubdiff φ₂ y := by
    filter_upwards [h.eventually_nhds] with y hy
    obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhds_iff.1 hy
    ext ξ; simp only [VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos]
    refine ⟨fun ⟨hb, ht, hall⟩ ↦ ⟨hy.self_of_nhds ▸ hb, hy.self_of_nhds ▸ ht, fun ε hε ↦ ?_⟩,
      fun ⟨hb, ht, hall⟩ ↦ ⟨hy.self_of_nhds ▸ hb, hy.self_of_nhds ▸ ht, fun ε hε ↦ ?_⟩⟩
    · obtain ⟨δ, hδ, h0⟩ := hall ε hε
      exact ⟨min δ δ', lt_min hδ hδ', fun z hz ↦ by
        have hz1 := h0 z (lt_of_lt_of_le hz (min_le_left _ _))
        have hball' : z ∈ Metric.ball y δ' :=
          Metric.mem_ball.2 (dist_eq_norm z y ▸ lt_of_lt_of_le hz (min_le_right _ _))
        rwa [hy.self_of_nhds, hball hball'] at hz1⟩
    · obtain ⟨δ, hδ, h0⟩ := hall ε hε
      exact ⟨min δ δ', lt_min hδ hδ', fun z hz ↦ by
        have hz1 := h0 z (lt_of_lt_of_le hz (min_le_left _ _))
        have hball' : z ∈ Metric.ball y δ' :=
          Metric.mem_ball.2 (dist_eq_norm z y ▸ lt_of_lt_of_le hz (min_le_right _ _))
        rwa [← hy.self_of_nhds, ← hball hball'] at hz1⟩
  intro ξ hξ; rw [VariationalAnalysis.mem_limitingSubdiff_iff] at hξ ⊢
  rcases hξ with ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hu.eventually (h.and hf_nhds))
  refine ⟨h.self_of_nhds ▸ hbot, h.self_of_nhds ▸ htop,
    fun k ↦ u (k + K), fun k ↦ η (k + K),
    fun k ↦ (hK (k + K) (Nat.le_add_left K k)).2 ▸ hmem (k + K),
    hu.comp (tendsto_add_atTop_nat K), ?_, hη.comp (tendsto_add_atTop_nat K)⟩
  simpa only [Function.comp_apply, h.self_of_nhds] using
    (hval.comp (tendsto_add_atTop_nat K)).congr fun k ↦
      congrArg EReal.toReal (hK (k + K) (Nat.le_add_left K k)).1

private lemma limitingSubdiff_congr_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ₁ φ₂ : E → EReal} {x : E} (h : φ₁ =ᶠ[𝓝 x] φ₂) :
    VariationalAnalysis.limitingSubdiff φ₁ x = VariationalAnalysis.limitingSubdiff φ₂ x :=
  Subset.antisymm (limitingSubdiff_subset_of_eventuallyEq h)
    (limitingSubdiff_subset_of_eventuallyEq h.symm)

private lemma hasDesingularizedKLAt_klPowerFun_of_comp_lojasiewiczProfile {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → EReal} (e : (Fin n → ℝ) ≃L[ℝ] E)
    {z₀ : Fin n → ℝ} (hne : (VariationalAnalysis.limitingSubdiff φ (e z₀)).Nonempty)
    {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 z₀) {η c θ : ℝ} (hc : 0 < c) (hθ : θ ∈ Set.Ico 0 1)
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (φ ∘ e) U ((φ ∘ e) z₀).toReal η
      (TauCeti.lojasiewiczProfile c θ)) :
    ∃ M > (0 : ℝ), ∃ q ∈ Set.Ico (0 : ℝ) 1,
      HasDesingularizedKLAt φ (e z₀) (klPowerFun M q) := by
  let M : ℝ := c * (‖(e : (Fin n → ℝ) →L[ℝ] E)‖ + 1) / (1 - θ)
  have hM : 0 < M := div_pos (mul_pos hc (by positivity)) (sub_pos.2 hθ.2)
  refine ⟨M, hM, θ, hθ, hasDesingularizedKLAt_iff.2 ⟨hne, ENNReal.ofReal η, e.symm ⁻¹' U,
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU),
    isKLDesingularizer_klPowerFun hM hθ (ENNReal.ofReal_pos.2 hkl.1.eta_pos),
    fun y hy hybot hytop hylt hyη ζ hζ ↦ ?_⟩⟩
  have hy_lt' : (φ y).toReal - (φ (e z₀)).toReal < η :=
    (ENNReal.ofReal_lt_ofReal_iff hkl.1.eta_pos).1 hyη
  have h1 := hkl.2 (e.symm y) hy (by simpa using hybot) (by simpa using hytop)
    ⟨by simpa using hylt, by simpa using (by linarith : (φ y).toReal < (φ (e z₀)).toReal + η)⟩
    (ζ.comp (e : (Fin n → ℝ) →L[ℝ] E))
    ((VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e).2 (by simpa using hζ))
  simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] at h1
  have hnorm : ‖ζ.comp (e : (Fin n → ℝ) →L[ℝ] E)‖ ≤ (‖(e : (Fin n → ℝ) →L[ℝ] E)‖ + 1) * ‖ζ‖ :=
    calc ‖ζ.comp (e : (Fin n → ℝ) →L[ℝ] E)‖
        ≤ ‖ζ‖ * ‖(e : (Fin n → ℝ) →L[ℝ] E)‖ := ζ.opNorm_comp_le _
      _ = ‖(e : (Fin n → ℝ) →L[ℝ] E)‖ * ‖ζ‖ := mul_comm _ _
      _ ≤ (‖(e : (Fin n → ℝ) →L[ℝ] E)‖ + 1) * ‖ζ‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg ζ)
  have hpos : 0 < (φ y).toReal - (φ (e z₀)).toReal := sub_pos.2 hylt
  have hd_eq : deriv (klPowerFun M θ) ((φ y).toReal - (φ (e z₀)).toReal) =
      (‖(e : (Fin n → ℝ) →L[ℝ] E)‖ + 1) *
        deriv (TauCeti.lojasiewiczProfile c θ) ((φ y).toReal - (φ (e z₀)).toReal) := by
    have h1d := (Real.hasDerivAt_rpow_const (x := (φ y).toReal - (φ (e z₀)).toReal)
      (p := 1 - θ) (Or.inl hpos.ne')).const_mul M
    rw [show M * ((1 - θ) * ((φ y).toReal - (φ (e z₀)).toReal) ^ (1 - θ - 1)) =
        M * (1 - θ) * ((φ y).toReal - (φ (e z₀)).toReal) ^ (-θ) by
      rw [← mul_assoc]; congr 2; ring] at h1d
    rw [klPowerFun_def, h1d.deriv, TauCeti.deriv_lojasiewiczProfile hθ.2 hpos]
    dsimp [M]; field_simp [(sub_pos.2 hθ.2).ne']
  rw [hd_eq, mul_assoc]; rw [TauCeti.deriv_lojasiewiczProfile hθ.2 hpos] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left hnorm (mul_pos hc (Real.rpow_pos_of_pos hpos (-θ))).le
  linarith

private lemma isDefinableEReal_forwardBackwardSurrogate_of {D : Real.OMinimalStructure} {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {L ϱ lam : ℝ} (hlam : 0 < lam)
    (hg_wc : IsWeaklyConvex ϱ g) (hrho_lam : ϱ * lam < 1)
    (hg_def : VariationalAnalysis.IsDefinableEReal D (g ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm))
    {fExt : (Fin n → ℝ) → ℝ} {gradExt : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_def : D.IsDefinableFun Set.univ fExt) (hgrad_def : D.IsDefinableMap Set.univ gradExt) :
    VariationalAnalysis.IsDefinableEReal D (fun z : Fin (n + 1) → ℝ ↦
      ((fExt (Fin.init z) - (lam / 2) * ∑ i : Fin n, (gradExt (Fin.init z) i) ^ 2 +
          ipgmSurrogateConst L ϱ lam * (z (Fin.last n)) ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.highOrderMoreauEnv g 2 lam
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Fin.init z - lam • gradExt (Fin.init z)))) := by
  have hinit : D.IsDefinableMap Set.univ (Fin.init : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
    ⟨IsDefinable.univ D _, fun i ↦ IsDefinableFun.proj (IsDefinable.univ D _) i.castSucc⟩
  have hf_z := hf_def.comp_map hinit (fun _ _ ↦ trivial)
  have hgrad_z := hgrad_def.comp hinit (fun _ _ ↦ trivial)
  have hnsq_z : D.IsDefinableFun Set.univ
      (fun z : Fin (n + 1) → ℝ ↦ ∑ i : Fin n, (gradExt (Fin.init z) i) ^ 2) := by
    have hsum : ∀ s : Finset (Fin n), D.IsDefinableFun Set.univ
        (fun z : Fin (n + 1) → ℝ ↦ ∑ i ∈ s, (gradExt (Fin.init z) i) ^ 2) := fun s ↦ by
      classical induction s using Finset.induction_on with
      | empty => simpa using IsDefinableFun.const (IsDefinable.univ D _) 0
      | insert a s ha ih =>
        exact (((hgrad_z.2 a).mul (hgrad_z.2 a)).add ih).congr fun z _ ↦ by
          simp [Finset.sum_insert ha, sq]
    exact hsum Finset.univ
  have hreal_z : D.IsDefinableFun Set.univ (fun z : Fin (n + 1) → ℝ ↦
      fExt (Fin.init z) - (lam / 2) * ∑ i : Fin n, (gradExt (Fin.init z) i) ^ 2 +
        ipgmSurrogateConst L ϱ lam * (z (Fin.last n)) ^ 2) := by
    have hε := IsDefinableFun.proj (IsDefinable.univ D _) (Fin.last n)
    exact ((hf_z.sub ((IsDefinableFun.const (IsDefinable.univ D _) (lam / 2)).mul hnsq_z)).add
      ((IsDefinableFun.const (IsDefinable.univ D _) (ipgmSurrogateConst L ϱ lam)).mul
        (hε.mul hε))).congr fun z _ ↦ by dsimp only [Function.comp_apply]; ring
  have hMoreau_def := isDefinableEReal_highOrderMoreauEnv hlam hg_def
    (highOrderMoreauEnv_ne_bot_of_weaklyConvex hg_wc hlam hrho_lam)
  have hF_map : D.IsDefinableMap Set.univ
      (fun z : Fin (n + 1) → ℝ ↦ Fin.init z - lam • gradExt (Fin.init z)) :=
    ⟨IsDefinable.univ D _, fun i ↦
      ((hinit.2 i).sub ((IsDefinableFun.const (IsDefinable.univ D _) lam).mul
        (hgrad_z.2 i))).congr fun z _ ↦ rfl⟩
  exact VariationalAnalysis.isDefinableEReal_add (VariationalAnalysis.isDefinableEReal_coe hreal_z)
    (isDefinableEReal_comp_definableMap hMoreau_def hF_map)

private lemma grad_coord_eq_fderiv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f ((EuclideanSpace.equiv (Fin n) ℝ).symm x))
    (i : Fin n) :
    (EuclideanSpace.equiv (Fin n) ℝ)
        (gradient f ((EuclideanSpace.equiv (Fin n) ℝ).symm x)) i =
      fderiv ℝ (f ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm) x (Pi.single i 1) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hfd : HasFDerivAt (f ∘ e) ((fderiv ℝ f (e x)).comp (e : (Fin n → ℝ) →L[ℝ] _)) x :=
    hf.hasFDerivAt.comp x e.toContinuousLinearMap.hasFDerivAt
  rw [hfd.fderiv]; change e.symm (gradient f (e x)) i = fderiv ℝ f (e x) (e (Pi.single i 1))
  rw [hf.hasGradientAt.hasFDerivAt.fderiv]; change _ = ⟪gradient f (e x), e (Pi.single i 1)⟫_ℝ
  rw [PiLp.inner_apply]; simp [e]

private lemma forwardBackwardSurrogate_comp_piSnocEquiv_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EReal)
    (L ϱ lam : ℝ) (hlam : 0 < lam) (z : Fin (n + 1) → ℝ) :
    (forwardBackwardSurrogate f g L ϱ lam ∘ piSnocEquiv) z =
      ((f ((EuclideanSpace.equiv (Fin n) ℝ).symm (Fin.init z)) -
          (lam / 2) * ∑ i : Fin n, ((EuclideanSpace.equiv (Fin n) ℝ)
            (gradient f ((EuclideanSpace.equiv (Fin n) ℝ).symm (Fin.init z))) i) ^ 2 +
          ipgmSurrogateConst L ϱ lam * (z (Fin.last n)) ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.highOrderMoreauEnv g 2 lam ((EuclideanSpace.equiv (Fin n) ℝ).symm
          (Fin.init z - lam • (EuclideanSpace.equiv (Fin n) ℝ)
            (gradient f ((EuclideanSpace.equiv (Fin n) ℝ).symm (Fin.init z))))) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  simp only [Function.comp_apply, piSnocEquiv_apply, forwardBackwardSurrogate_apply,
    VariationalAnalysis.forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g hlam.ne']
  have hnsq : ‖gradient f (e (Fin.init z))‖ ^ 2 =
      ∑ i : Fin n, (e.symm (gradient f (e (Fin.init z))) i) ^ 2 := by
    conv_lhs => rw [← e.apply_symm_apply (gradient f (e (Fin.init z))), EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [e, Real.norm_eq_abs, sq_abs]
  have hstep : e (Fin.init z) - lam • gradient f (e (Fin.init z)) =
      e (Fin.init z - lam • e.symm (gradient f (e (Fin.init z)))) := by
    rw [map_sub, map_smul, e.apply_symm_apply]
  change ((f (e (Fin.init z)) - (lam / 2) * ‖gradient f (e (Fin.init z))‖ ^ 2 : ℝ) : EReal) +
      VariationalAnalysis.highOrderMoreauEnv g 2 lam
        (e (Fin.init z) - lam • gradient f (e (Fin.init z))) +
      ((ipgmSurrogateConst L ϱ lam * (z (Fin.last n)) ^ 2 : ℝ) : EReal) = _
  dsimp only [e] at hnsq hstep ⊢
  simp only [ContinuousLinearEquiv.symm_symm] at hnsq hstep
  rw [hnsq, hstep, add_assoc, add_comm (VariationalAnalysis.highOrderMoreauEnv _ _ _ _),
    ← add_assoc, ← EReal.coe_add]

/-- When `f` is `C²` at `xBar` and `g` is `ϱ`-weakly convex (`0 < lam`, `ϱ * lam < 1`),
`forwardBackwardSurrogate f g L ϱ lam` is `C¹` at `(xBar, εBar)` with nonempty subdiff. -/
theorem contDiffAt_forwardBackwardSurrogate_of_weaklyConvex {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {L ϱ lam : ℝ} {xBar : EuclideanSpace ℝ (Fin n)} (εBar : ℝ) (hf : ContDiffAt ℝ 2 f xBar)
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) :
    ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (forwardBackwardSurrogate f g L ϱ lam p).toReal) (xBar, εBar) ∧
      (VariationalAnalysis.limitingSubdiff
        (forwardBackwardSurrogate f g L ϱ lam) (xBar, εBar)).Nonempty := by
  let H := EuclideanSpace ℝ (Fin n)
  let lam' : ℝ≥0 := (lam / (1 - ϱ * lam)).toNNReal
  have hlam' : 0 < lam' := Real.toNNReal_pos.2 (div_pos hlam (sub_pos.2 hrho_lam))
  let M_s : H → ℝ := fun z ↦ (TauCeti.moreauYosida (shiftQuad g ϱ) lam' z).toReal
  have hM_grad (z : H) : HasGradientAt M_s
      ((lam' : ℝ)⁻¹ • (z - VariationalAnalysis.proximalOp (shiftQuad g ϱ) lam' z)) z :=
    VariationalAnalysis.hasGradientAt_toReal_moreauYosida
      (shiftQuad_isProperPotential hg) (shiftQuad_convex_epigraph hg) (shiftQuad_lsc hg) hlam' z
  have hMs_cd : ContDiff ℝ 1 M_s := by
    refine contDiff_one_iff_fderiv.2 ⟨fun z ↦ (hM_grad z).hasFDerivAt.differentiableAt, ?_⟩
    have hcont : Continuous (gradient M_s) :=
      (VariationalAnalysis.lipschitzWith_gradient_toReal_moreauYosida
        (shiftQuad_isProperPotential hg) (shiftQuad_convex_epigraph hg) (shiftQuad_lsc hg)
        hlam').continuous
    have hfd : fderiv ℝ M_s = fun z ↦ innerSL ℝ (gradient M_s z) := funext fun z ↦ by
      rw [(hM_grad z).hasFDerivAt.fderiv, (hM_grad z).gradient]; rfl
    rw [hfd]; exact (innerSL ℝ (E := H)).continuous.comp hcont
  have hM_eq (y : H) : (VariationalAnalysis.highOrderMoreauEnv g 2 lam y).toReal =
      M_s ((1 - ϱ * lam)⁻¹ • y) - ϱ / (2 * (1 - ϱ * lam)) * ‖y‖ ^ 2 := by
    have hmy := highOrderMoreauEnv_weaklyConvex_eq_moreauYosida_shiftQuad g hlam hrho_lam y
    dsimp only [M_s]
    rw [hmy, EReal.toReal_add (highOrderMoreauEnv_ne_top_of_weaklyConvex hg (lam := lam) y)
        (highOrderMoreauEnv_ne_bot_of_weaklyConvex hg hlam hrho_lam y)
        (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]; ring
  have hM_cd :
      ContDiff ℝ 1 (fun y : H ↦ (VariationalAnalysis.highOrderMoreauEnv g 2 lam y).toReal) :=
    contDiff_iff_contDiffAt.2 fun y ↦
      (((hMs_cd.contDiffAt.comp y (contDiffAt_id.const_smul (1 - ϱ * lam)⁻¹)).sub
        ((contDiffAt_id.norm_sq ℝ).const_smul (ϱ / (2 * (1 - ϱ * lam))))).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by
          dsimp only [Function.comp_def, id_eq, smul_eq_mul]; exact hM_eq z))
  have hsur_eq (p : H × ℝ) : forwardBackwardSurrogate f g L ϱ lam p =
      ((f p.1 - (lam / 2) * ‖gradient f p.1‖ ^ 2 +
        (VariationalAnalysis.highOrderMoreauEnv g 2 lam (p.1 - lam • gradient f p.1)).toReal +
        ipgmSurrogateConst L ϱ lam * p.2 ^ 2 : ℝ) : EReal) := by
    rw [forwardBackwardSurrogate_apply,
      VariationalAnalysis.forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g hlam.ne' p.1]
    have hbot := highOrderMoreauEnv_ne_bot_of_weaklyConvex hg hlam hrho_lam
      (p.1 - lam • gradient f p.1)
    have htop := highOrderMoreauEnv_ne_top_of_weaklyConvex hg (lam := lam)
      (p.1 - lam • gradient f p.1)
    conv_lhs => rw [← EReal.coe_toReal htop hbot]
    rw [← EReal.coe_add, ← EReal.coe_add]
  have htoReal_eq (p : H × ℝ) : (forwardBackwardSurrogate f g L ϱ lam p).toReal =
      f p.1 - (lam / 2) * ‖gradient f p.1‖ ^ 2 +
        (VariationalAnalysis.highOrderMoreauEnv g 2 lam (p.1 - lam • gradient f p.1)).toReal +
        ipgmSurrogateConst L ϱ lam * p.2 ^ 2 := by rw [hsur_eq p, EReal.toReal_coe]
  have hf1 : ContDiffAt ℝ 1 f xBar := hf.of_le one_le_two
  have hg1 : ContDiffAt ℝ 1 (gradient f) xBar := hf.gradient_right le_rfl
  have hcd : ContDiffAt ℝ 1 (fun p : H × ℝ ↦
      (forwardBackwardSurrogate f g L ϱ lam p).toReal) (xBar, εBar) :=
    ((((hf1.comp (xBar, εBar) contDiffAt_fst).sub
      (((hg1.comp (xBar, εBar) contDiffAt_fst).norm_sq ℝ).const_smul (lam / 2))).add
      (hM_cd.contDiffAt.comp (xBar, εBar) (contDiffAt_fst.sub
        ((hg1.comp (xBar, εBar) contDiffAt_fst).const_smul lam)))).add
      ((contDiffAt_snd.pow 2).const_smul (ipgmSurrogateConst L ϱ lam))).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by
        dsimp only [Function.comp_def, smul_eq_mul]; exact htoReal_eq p)
  refine ⟨hcd, ?_⟩
  rw [show forwardBackwardSurrogate f g L ϱ lam =
      fun p ↦ ((forwardBackwardSurrogate f g L ϱ lam p).toReal : EReal) from
    funext fun p ↦ (hsur_eq p).trans (by rw [htoReal_eq p]),
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd]
  exact Set.singleton_nonempty _

/-- `Remark 3.23(ii)`: if `f` is `C¹` and semialgebraic and `g` is `ϱ`-weakly convex and
semialgebraic (`0 < lam`, `ϱ * lam < 1`), then `∇f` and `forwardBackwardSurrogate` are
semialgebraic and satisfy the power-law KL property (`klPowerFun M q`) wherever `∂ℱ_λ ≠ ∅`. -/
theorem remark_kl_surrogate_semialgebraic {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {L ϱ lam : ℝ} (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (hf_cd : ContDiff ℝ 1 f)
    (hf_sa : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (f ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm))
    (hg_wc : IsWeaklyConvex ϱ g)
    (hg_sa : VariationalAnalysis.IsSemialgebraicEReal
      (g ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)) :
    Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ
        ((EuclideanSpace.equiv (Fin n) ℝ) ∘ gradient f ∘
          (EuclideanSpace.equiv (Fin n) ℝ).symm) ∧
      VariationalAnalysis.IsSemialgebraicEReal
        (forwardBackwardSurrogate f g L ϱ lam ∘ piSnocEquiv) ∧
      ∀ (xBar : EuclideanSpace ℝ (Fin n)) (εBar : ℝ),
        (VariationalAnalysis.limitingSubdiff
          (forwardBackwardSurrogate f g L ϱ lam) (xBar, εBar)).Nonempty →
        ∃ M > (0 : ℝ), ∃ q ∈ Set.Ico (0 : ℝ) 1,
          HasDesingularizedKLAt (forwardBackwardSurrogate f g L ϱ lam) (xBar, εBar)
            (klPowerFun M q) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let D := Real.semialgebraicOMinimalStructure
  have hfe_cd : ContDiff ℝ 1 (f ∘ e) := hf_cd.comp e.toContinuousLinearMap.contDiff
  have hgrad_eq (x : Fin n → ℝ) (i : Fin n) :
      e.symm (gradient f (e x)) i = partialDeriv i (f ∘ e) x := by
    dsimp only [e]; simp only [ContinuousLinearEquiv.symm_symm]
    rw [grad_coord_eq_fderiv (hf_cd.differentiable one_ne_zero _) i]
    have hupd : HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i (1 : ℝ)) (x i) :=
      hasDerivAt_pi.2 fun j ↦ by
        by_cases hj : j = i
        · subst hj
          simpa [Pi.single_eq_same] using (hasDerivAt_id' (x j)).congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ Function.update_self j t x)
        · simpa [Pi.single_eq_of_ne hj] using (hasDerivAt_const (x i) (x j)).congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ Function.update_of_ne hj t x)
    have hcomp : HasDerivAt (fun t : ℝ ↦ (f ∘ e) (Function.update x i t))
        (fderiv ℝ (f ∘ e) x (Pi.single i 1)) (x i) := by
      have hf' : HasFDerivAt (f ∘ e) (fderiv ℝ (f ∘ e) x) (Function.update x i (x i)) := by
        rw [Function.update_eq_self]; exact (hfe_cd.differentiable one_ne_zero x).hasFDerivAt
      simpa only [Function.comp_def] using hf'.comp_hasDerivAt (x i) hupd
    exact hcomp.deriv.symm
  have hgrad_sa : D.IsDefinableMap Set.univ (e.symm ∘ gradient f ∘ e) := by
    refine ⟨IsDefinable.univ D n, fun i ↦ ?_⟩
    have hdom : {x : Fin n → ℝ | x ∈ Set.univ ∧
        DifferentiableAt ℝ (fun t : ℝ ↦ (f ∘ e) (Function.update x i t)) (x i)} = Set.univ := by
      ext x; simp only [mem_ofPred_eq, mem_univ, true_and, iff_true]
      exact ((hfe_cd.differentiable one_ne_zero).comp
        (differentiable_pi.2 fun j ↦ by by_cases hji : j = i <;> simp [hji])).differentiableAt
    have hp := IsDefinableFun.partialDeriv isOpen_univ hf_sa i
    rw [hdom] at hp; exact hp.congr fun x _ ↦ (hgrad_eq x i).symm
  have hsur_def := isDefinableEReal_forwardBackwardSurrogate_of (L := L) hlam hg_wc hrho_lam
    ⟨hg_sa.1, Real.mem_semialgebraicOMinimalStructure_definableSets_iff.2 hg_sa.2⟩ hf_sa hgrad_sa
  have hsur_eq : forwardBackwardSurrogate f g L ϱ lam ∘ piSnocEquiv = fun z : Fin (n + 1) → ℝ ↦
      ((f (e (Fin.init z)) - (lam / 2) * ∑ i : Fin n, (e.symm (gradient f (e (Fin.init z))) i) ^ 2 +
          ipgmSurrogateConst L ϱ lam * (z (Fin.last n)) ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.highOrderMoreauEnv g 2 lam
          (e (Fin.init z - lam • e.symm (gradient f (e (Fin.init z))))) :=
    funext (forwardBackwardSurrogate_comp_piSnocEquiv_apply f g L ϱ lam hlam)
  have hsur_sa : VariationalAnalysis.IsSemialgebraicEReal
      (forwardBackwardSurrogate f g L ϱ lam ∘ piSnocEquiv) := by
    rw [hsur_eq]
    exact ⟨hsur_def.1, Real.mem_semialgebraicOMinimalStructure_definableSets_iff.1 hsur_def.2⟩
  refine ⟨hgrad_sa, hsur_sa, fun xBar εBar hne ↦ ?_⟩
  let z₀ : Fin (n + 1) → ℝ := piSnocEquiv.symm (xBar, εBar)
  obtain ⟨U, hU, η, c, θ, hc, hθ, hkl⟩ :=
    VariationalAnalysis.exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal hsur_sa z₀
  have hne' : (VariationalAnalysis.limitingSubdiff
      (forwardBackwardSurrogate f g L ϱ lam) (piSnocEquiv z₀)).Nonempty := by simpa [z₀] using hne
  have hres := hasDesingularizedKLAt_klPowerFun_of_comp_lojasiewiczProfile
    piSnocEquiv hne' hU hc hθ hkl
  rwa [piSnocEquiv.apply_symm_apply _] at hres

/-- `Remark 3.23(ii)` (`C²` specialization): if `f` is `C²` and semialgebraic and `g` is
`ϱ`-weakly convex and semialgebraic (`0 < lam`, `ϱ * lam < 1`), then
`forwardBackwardSurrogate f g L ϱ lam` satisfies `HasKLPropertyAt` and
`HasDesingularizedKLAt ... (klPowerFun M q)` at every `(xBar, εBar)`. -/
theorem remark_kl_surrogate_semialgebraic_of_contDiff_two {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {L ϱ lam : ℝ} (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (hf_cd : ContDiff ℝ 2 f)
    (hf_sa : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (f ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm))
    (hg_wc : IsWeaklyConvex ϱ g)
    (hg_sa : VariationalAnalysis.IsSemialgebraicEReal
      (g ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm))
    (xBar : EuclideanSpace ℝ (Fin n)) (εBar : ℝ) :
    HasKLPropertyAt (forwardBackwardSurrogate f g L ϱ lam) (xBar, εBar) ∧
      ∃ M > (0 : ℝ), ∃ q ∈ Set.Ico (0 : ℝ) 1,
        HasDesingularizedKLAt (forwardBackwardSurrogate f g L ϱ lam) (xBar, εBar)
          (klPowerFun M q) := by
  obtain ⟨M, hM, q, hq, hdes⟩ := (remark_kl_surrogate_semialgebraic (L := L) hlam hrho_lam
    (hf_cd.of_le one_le_two) hf_sa hg_wc hg_sa).2.2 xBar εBar
    (contDiffAt_forwardBackwardSurrogate_of_weaklyConvex (L := L) εBar hf_cd.contDiffAt
      hg_wc hlam hrho_lam).2
  exact ⟨hasKLPropertyAt_iff.2 ⟨_, hdes⟩, M, hM, q, hq, hdes⟩

/-- `Remark 3.23(i)`: if `f` is real-analytic at `xBar` and `g` is `ϱ`-weakly convex and
semialgebraic (`0 < lam`, `ϱ * lam < 1`), then `forwardBackwardSurrogate f g L ϱ lam` satisfies
`HasKLPropertyAt` and `HasDesingularizedKLAt ... (klPowerFun M q)` at `(xBar, εBar)`. -/
theorem remark_kl_surrogate_analytic_semialgebraic {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {L ϱ lam : ℝ} {xBar : EuclideanSpace ℝ (Fin n)} (εBar : ℝ)
    (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (hf_an : AnalyticAt ℝ f xBar)
    (hg_wc : IsWeaklyConvex ϱ g)
    (hg_sa : VariationalAnalysis.IsSemialgebraicEReal
      (g ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)) :
    HasKLPropertyAt (forwardBackwardSurrogate f g L ϱ lam) (xBar, εBar) ∧
      ∃ M > (0 : ℝ), ∃ q ∈ Set.Ico (0 : ℝ) 1,
        HasDesingularizedKLAt (forwardBackwardSurrogate f g L ϱ lam) (xBar, εBar)
          (klPowerFun M q) := by
  classical
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let D := Real.restrictedAnalyticOMinimalStructure; let x₀ : Fin n → ℝ := e.symm xBar
  have hfe_an : AnalyticAt ℝ (f ∘ e) x₀ := hf_an.comp
    ((ContinuousLinearMap.analyticOnNhd (e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) univ)
      x₀ trivial)
  obtain ⟨U, hU_an, hUo, hx₀U⟩ := eventually_nhds_iff.1 hfe_an.eventually_analyticAt
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hx₀U)
  let a : Fin n → ℝ := fun i ↦ x₀ i - r; let b : Fin n → ℝ := fun i ↦ x₀ i + r
  let B : Set (Fin n → ℝ) := Real.compactBox a b
  have hab : ∀ i : Fin n, a i < b i := fun i ↦ by dsimp [a, b]; linarith
  have hB_eq : B = Metric.closedBall x₀ r := by
    ext x; simp only [B, Real.mem_compactBox_iff, Metric.mem_closedBall, dist_pi_le_iff hr_pos.le,
      Real.dist_eq, abs_le, a, b]
    exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hB_sub : B ⊆ U := hB_eq ▸ hr_sub
  have hf_B : D.IsDefinableFun B (f ∘ e) :=
    Real.isDefinableFun_compactBox_restrictedAnalytic_of_analyticOnNhd hab hUo hB_sub hU_an
  have hgrad_an (i : Fin n) : AnalyticOnNhd ℝ (fun x ↦ fderiv ℝ (f ∘ e) x (Pi.single i 1)) U :=
    fun x hx ↦ (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1) :
      ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).analyticOnNhd univ) _ trivial).comp
      (AnalyticOnNhd.fderiv hU_an x hx)
  have hgrad_B (i : Fin n) : D.IsDefinableFun B (fun x ↦ e.symm (gradient f (e x)) i) :=
    (Real.isDefinableFun_compactBox_restrictedAnalytic_of_analyticOnNhd hab hUo hB_sub
      (hgrad_an i)).congr fun x hx ↦ by
      have hf_diff : DifferentiableAt ℝ f ((EuclideanSpace.equiv (Fin n) ℝ).symm x) := by
        have hcomp : DifferentiableAt ℝ ((f ∘ e) ∘ e.symm) (e x) :=
          ((e.symm_apply_apply x).symm ▸ (hU_an x (hB_sub hx)).differentiableAt).comp (e x)
            (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).differentiableAt
        exact hcomp.congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by dsimp [Function.comp_apply]; rw [e.apply_symm_apply])
      exact (grad_coord_eq_fderiv hf_diff i).symm
  have hB_def : D.IsDefinable B := hf_B.definable_domain
  let fExt : (Fin n → ℝ) → ℝ := fun x ↦ if x ∈ B then f (e x) else 0
  let gradExt : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun x i ↦ if x ∈ B then e.symm (gradient f (e x)) i else 0
  have hf_ext : D.IsDefinableFun Set.univ fExt := by
    rw [← union_compl_self B]; exact IsDefinableFun.glue hf_B
      (IsDefinableFun.const hB_def.compl 0) (fun x hx ↦ by simp [fExt, hx])
      (fun x hx ↦ by simp [fExt, hx.2])
  have hgrad_ext : D.IsDefinableMap Set.univ gradExt :=
    ⟨IsDefinable.univ D n, fun i ↦ by
      rw [← union_compl_self B]; exact IsDefinableFun.glue (hgrad_B i)
        (IsDefinableFun.const hB_def.compl 0) (fun x hx ↦ by simp [gradExt, hx])
        (fun x hx ↦ by simp [gradExt, hx.2])⟩
  let Φ : (Fin (n + 1) → ℝ) → EReal := fun z ↦
    ((fExt (Fin.init z) - (lam / 2) * ∑ i : Fin n, (gradExt (Fin.init z) i) ^ 2 +
        ipgmSurrogateConst L ϱ lam * (z (Fin.last n)) ^ 2 : ℝ) : EReal) +
      VariationalAnalysis.highOrderMoreauEnv g 2 lam
        (e (Fin.init z - lam • gradExt (Fin.init z)))
  have hΦ_def := isDefinableEReal_forwardBackwardSurrogate_of (L := L) hlam hg_wc hrho_lam
    (VariationalAnalysis.isDefinableEReal_of_isSemialgebraicEReal D hg_sa) hf_ext hgrad_ext
  let z₀ : Fin (n + 1) → ℝ := piSnocEquiv.symm (xBar, εBar)
  obtain ⟨U₀, hU₀, η, c, θ, hc, hθ, hkl⟩ :=
    exists_lojasiewiczProfile_subdiffKL_of_isDefinableEReal_of_isPolynomiallyBounded
      Real.isPolynomiallyBounded_restrictedAnalyticOMinimalStructure hΦ_def z₀
  have hinit_cont : Continuous (Fin.init : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
    continuous_pi fun i ↦ continuous_apply i.castSucc
  let W : Set (Fin (n + 1) → ℝ) := Fin.init ⁻¹' Metric.ball x₀ r
  have hW : W ∈ 𝓝 z₀ := hinit_cont.continuousAt.preimage_mem_nhds
    (by rw [show Fin.init z₀ = x₀ by simp [z₀, x₀, e]]; exact Metric.ball_mem_nhds x₀ hr_pos)
  have hagree : ∀ z ∈ W, Φ z = (forwardBackwardSurrogate f g L ϱ lam ∘ piSnocEquiv) z :=
    fun z hz ↦ by
      have hzB : Fin.init z ∈ B := hB_eq ▸ Metric.ball_subset_closedBall hz
      rw [forwardBackwardSurrogate_comp_piSnocEquiv_apply f g L ϱ lam hlam z]
      dsimp only [Φ, fExt, gradExt, e]
      simp only [hzB, ↓reduceIte, ContinuousLinearEquiv.symm_symm]
  have hkl_comp : VariationalAnalysis.SatisfiesSubdiffKLOn
      (forwardBackwardSurrogate f g L ϱ lam ∘ piSnocEquiv) (U₀ ∩ W)
      ((forwardBackwardSurrogate f g L ϱ lam ∘ piSnocEquiv) z₀).toReal η
      (TauCeti.lojasiewiczProfile c θ) := by
    have hkl' : VariationalAnalysis.SatisfiesSubdiffKLOn Φ U₀ (Φ z₀).toReal η
        (TauCeti.lojasiewiczProfile c θ) := hkl
    have hΦ_z0 := congrArg EReal.toReal (hagree z₀ (mem_of_mem_nhds hW))
    refine ⟨hkl'.1, fun z ⟨hzU, hzW⟩ hzbot hztop hzval ξ hξ ↦ ?_⟩
    have hnhds : Φ =ᶠ[𝓝 z] (forwardBackwardSurrogate f g L ϱ lam ∘ piSnocEquiv) := by
      filter_upwards [(Metric.isOpen_ball.preimage hinit_cont).mem_nhds hzW] with w hw using
        hagree w hw
    have heq_z := hagree z hzW
    have hξ' : ξ ∈ VariationalAnalysis.limitingSubdiff Φ z := by
      rwa [limitingSubdiff_congr_nhds hnhds]
    have hzbot' : Φ z ≠ ⊥ := by rwa [heq_z]
    have hztop' : Φ z ≠ ⊤ := by rwa [heq_z]
    have hzval' : (Φ z).toReal ∈ Set.Ioo (Φ z₀).toReal ((Φ z₀).toReal + η) := by
      simpa only [heq_z, hΦ_z0] using hzval
    simpa only [heq_z, hΦ_z0] using hkl'.2 z hzU hzbot' hztop' hzval' ξ hξ'
  have hne := (contDiffAt_forwardBackwardSurrogate_of_weaklyConvex (L := L) εBar hf_an.contDiffAt
    hg_wc hlam hrho_lam).2
  have hne' : (VariationalAnalysis.limitingSubdiff
      (forwardBackwardSurrogate f g L ϱ lam) (piSnocEquiv z₀)).Nonempty := by simpa [z₀] using hne
  obtain ⟨M, hM, q, hq, hdes⟩ := hasDesingularizedKLAt_klPowerFun_of_comp_lojasiewiczProfile
    piSnocEquiv hne' (Filter.inter_mem hU₀ hW) hc hθ hkl_comp
  rw [piSnocEquiv.apply_symm_apply _] at hdes
  exact ⟨hasKLPropertyAt_iff.2 ⟨_, hdes⟩, M, hM, q, hq, hdes⟩

end RemarkKL

end Papers.arxiv_2307_15596
