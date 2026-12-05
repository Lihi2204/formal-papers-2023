module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "A shooting-Newton procedure for solving fractional terminal value problems",
   arXiv:2312.08516v1, https://arxiv.org/abs/2312.08516, DOI:
   https://doi.org/10.1016/j.amc.2024.129164. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.ContinuousMapZero
public import Papers.arxiv_2312_08516.Defs

import PaperLib.Analysis.SpecialFunctions.MittagLeffler
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.ContinuousMap.Local

/-!
# Linear Riemann–Liouville Volterra Operators, Variational Propagators, and Linear Superposition

Develops the Banach-space operator theory for linear Riemann–Liouville fractional Volterra equations
on $C([0, T], F)$ for `arXiv:2312.08516v1` under standard Lean axioms:

- Continuous linear Riemann–Liouville integration and Volterra multiplication-integration operators
  on $C([0, T], F)$, Mittag-Leffler Neumann-series invertibility of $I - \mathcal{V}_K$, and
  $C^\infty$ smoothness of the Volterra resolvent.
- Canonical global existence and uniqueness of `linearVariationalMatrix` for linear matrix Volterra
  variational equations $\Phi(t) = I + I_{0^+}^\alpha(A \Phi)(t)$ on $[0, T]$.
- Canonical global existence, uniqueness, and initial-value superposition identity
  $y(t, \rho_1) - y(t, \rho_2) = \Phi(t)(\rho_1 - \rho_2)$ of `nonautoLinearFlow` for
  non-autonomous affine-linear fractional problems $y^{(\alpha)}(t) = A(t) y(t) + b(t)$.

## Main declarations

- `Papers.«arxiv-2312.08516».rlIntegralCLM`, `Papers.«arxiv-2312.08516».rlVolterraOpCLM`,
  `Papers.«arxiv-2312.08516».isInvertible_id_sub_rlVolterraOpCLM`,
  `Papers.«arxiv-2312.08516».contDiff_rlVolterraInverse`.
- `Papers.«arxiv-2312.08516».linearVariationalMatrix`,
  `Papers.«arxiv-2312.08516».existsUnique_linearVolterraVariationalSolution`.
- `Papers.«arxiv-2312.08516».nonautoLinearFlow`,
  `Papers.«arxiv-2312.08516».existsUnique_nonautoLinearVolterraIVPSolution`,
  `Papers.«arxiv-2312.08516».nonautoLinearFlow_sub_eq_linearVariationalMatrix`.

## Source correspondence

- `ShootingNewton5.tex` (`arXiv:2312.08516v1`):
  - `\label{varpro}`, `\label{Phi}` (Section 2, Theorem 1, lines 248–254):
    `linearVariationalMatrix`, `existsUnique_linearVolterraVariationalSolution`.
  - `\label{linear}`, `\label{linp}` (Section 2, Theorem 4, lines 355–375):
    `nonautoLinearFlow`, `existsUnique_nonautoLinearVolterraIVPSolution`,
    `nonautoLinearFlow_sub_eq_linearVariationalMatrix`.
-/

public section

namespace Papers.arxiv_2312_08516

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

/-- Constant-curve embedding $F \to_L C(K, F)$ on a compact space $K$. -/
noncomputable def constCLM (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : F →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const K, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun v ↦ by rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun _ ↦ le_rfl

@[simp, grind =] theorem constCLM_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F) (t : K) :
    constCLM K F v t = v := by rfl

/-- Left-composition continuous bilinear operator $(F \to_L F) \to_L (F \to_L F) \to_L (F \to_L F)$.
-/
noncomputable def mulOpCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ A.comp B
          map_add' := fun _ _ ↦ ContinuousLinearMap.comp_add _ _ _
          map_smul' := fun _ _ ↦ ContinuousLinearMap.comp_smul _ _ _ }
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl } 1
    fun A B ↦ by simpa using A.opNorm_comp_le B

@[simp, grind =] theorem mulOpCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : F →L[ℝ] F) : mulOpCLM F A B = A.comp B := by rfl

/-- Continuous linear Riemann–Liouville fractional integration operator $I_{0^+}^\alpha$ on
$C([0, T], F)$. -/
noncomputable def rlIntegralCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α T : ℝ) (hα : 0 < α) (hT : 0 ≤ T) : C(Icc 0 T, F) →L[ℝ] C(Icc 0 T, F) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun t ↦ riemannLiouvilleIntegral α 0 (fun x ↦ u (Set.projIcc 0 T hT x)) t.1,
          (continuousOn_riemannLiouvilleIntegral hα hT
            (u.continuous.comp (continuous_projIcc (h := hT))).continuousOn).comp_continuous
              continuous_subtype_val fun t ↦ t.2⟩
      map_add' := fun u v ↦ by
        ext t
        have hu : RiemannLiouvilleIntegrable α 0 (fun x ↦ u (Set.projIcc 0 T hT x)) t.1 :=
          ContinuousOn.riemannLiouvilleIntegrable hα
            (u.continuous.comp (continuous_projIcc (h := hT))).continuousOn
        have hv : RiemannLiouvilleIntegrable α 0 (fun x ↦ v (Set.projIcc 0 T hT x)) t.1 :=
          ContinuousOn.riemannLiouvilleIntegrable hα
            (v.continuous.comp (continuous_projIcc (h := hT))).continuousOn
        exact riemannLiouvilleIntegral_add hu hv
      map_smul' := fun c u ↦ by ext t; exact riemannLiouvilleIntegral_const_smul α 0 c _ t.1 }
    (T ^ α / Real.Gamma (α + 1))
    fun u ↦ by
      have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
      have hle := norm_riemannLiouvilleIntegral_le (a := 0) (x := t.1) (M := ‖u‖)
        (f := fun x ↦ u (Set.projIcc 0 T hT x)) hα t.2.1
        fun x _ ↦ ContinuousMap.norm_coe_le_norm u _
      rw [sub_zero] at hle
      exact hle.trans <| (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.2.1 t.2.2 hα.le) (norm_nonneg u))
        hG.le).trans_eq (by ring)

@[simp, grind =] theorem rlIntegralCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (u : C(Icc 0 T, F)) (t : Icc 0 T) :
    rlIntegralCLM α T hα hT u t =
      riemannLiouvilleIntegral α 0 (fun x ↦ u (Set.projIcc 0 T hT x)) t.1 := by rfl

/-- Continuous bilinear Riemann–Liouville Volterra operator $(K, u) \mapsto I_{0^+}^\alpha(K u)$ on
$C([0, T], F)$. -/
noncomputable def rlVolterraOpCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α T : ℝ) (hα : 0 < α) (hT : 0 ≤ T) :
    C(Icc 0 T, F →L[ℝ] F) →L[ℝ] C(Icc 0 T, F) →L[ℝ] C(Icc 0 T, F) :=
  (ContinuousLinearMap.compL ℝ C(Icc 0 T, F) C(Icc 0 T, F) C(Icc 0 T, F)
    (rlIntegralCLM α T hα hT)).comp ContinuousMap.applyContinuousLinearMap

@[simp, grind =] theorem rlVolterraOpCLM_apply {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (K : C(Icc 0 T, F →L[ℝ] F))
    (u : C(Icc 0 T, F)) (t : Icc 0 T) :
    rlVolterraOpCLM α T hα hT K u t =
      riemannLiouvilleIntegral α 0
        (fun x ↦ K (Set.projIcc 0 T hT x) (u (Set.projIcc 0 T hT x))) t.1 := by
  simp [rlVolterraOpCLM, ContinuousMap.applyContinuousLinearMap_apply]

/-- Inductive Mittag-Leffler norm bound for iterated Riemann–Liouville integrals on $[0, t]$. -/
theorem rlIntegral_iterated_step {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α L M t : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (hM : 0 ≤ M) (ht : 0 ≤ t) (n : ℕ) {ψ : ℝ → F}
    (hψ : ∀ x ∈ Ioo 0 t, ‖ψ x‖ ≤ L * ((L * x ^ α) ^ n / Real.Gamma (α * n + 1) * M)) :
    ‖riemannLiouvilleIntegral α 0 ψ t‖ ≤
      (L * t ^ α) ^ (n + 1) / Real.Gamma (α * ↑(n + 1) + 1) * M := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · rw [riemannLiouvilleIntegral_same, norm_zero]
    have hG : 0 < Real.Gamma (α * ↑(n + 1) + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  · have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hGn : 0 < Real.Gamma (α * n + 1) := Real.Gamma_pos_of_pos (by positivity)
    let C : ℝ := L ^ (n + 1) * M / Real.Gamma (α * n + 1)
    have hpow_cont : ContinuousOn (fun x : ℝ ↦ (x - 0) ^ (α * n)) (Icc 0 t) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [continuousOn_const]
      · have hpos : 0 < α * (n : ℝ) := mul_pos hα (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
        exact (continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hpos.le
    have hdom : IntegrableOn
        (fun x : ℝ ↦ ((t - x) ^ (α - 1) / Real.Gamma α) * (C * (x - 0) ^ (α * n))) (Ioo 0 t) := by
      refine ((riemannLiouvilleIntegrable_iff.mp
        (ContinuousOn.riemannLiouvilleIntegrable hα hpow_cont)).const_mul C).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      rw [smul_eq_mul]; ring
    have hle : ‖riemannLiouvilleIntegral α 0 ψ t‖ ≤
        ∫ x in Ioo 0 t, ((t - x) ^ (α - 1) / Real.Gamma α) * (C * (x - 0) ^ (α * n)) := by
      rw [riemannLiouvilleIntegral_def]
      refine norm_integral_le_of_norm_le hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have htx : 0 < t - x := sub_pos.mpr hx.2
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos htx _),
        abs_of_pos hGα]
      refine mul_le_mul_of_nonneg_left ((hψ x hx).trans_eq ?_) (by positivity)
      rw [sub_zero, mul_pow, ← Real.rpow_natCast (x ^ α), ← Real.rpow_mul hx.1.le]
      dsimp [C]; ring
    have hpull : (∫ x in Ioo 0 t, ((t - x) ^ (α - 1) / Real.Gamma α) * (C * (x - 0) ^ (α * n))) =
        C * riemannLiouvilleIntegral α 0 (fun x ↦ (x - 0) ^ (α * n)) t := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by rw [smul_eq_mul]; ring
    refine hle.trans_eq ?_
    have hn_neg1 : (-1 : ℝ) < α * (n : ℝ) := by
      have : (0 : ℝ) ≤ α * (n : ℝ) := by positivity
      linarith
    rw [hpull, riemannLiouvilleIntegral_sub_rpow hα hn_neg1 ht0]
    dsimp [C]
    rw [sub_zero, show α + α * (n : ℝ) = α * ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      mul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht0.le]
    field_simp [hGn.ne']

private lemma isInvertible_id_sub_of_summable_pow {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] X) (hsum : Summable fun n : ℕ ↦ L ^ n) :
    (ContinuousLinearMap.id ℝ X - L).IsInvertible := by
  obtain ⟨R, hR⟩ := hsum
  have hgeom : ∀ N : ℕ,
      (ContinuousLinearMap.id ℝ X - L) ∘L (∑ n ∈ Finset.range N, L ^ n) =
        ContinuousLinearMap.id ℝ X - L ^ N ∧
      (∑ n ∈ Finset.range N, L ^ n) ∘L (ContinuousLinearMap.id ℝ X - L) =
        ContinuousLinearMap.id ℝ X - L ^ N := by
    intro N
    induction N with
    | zero => simp [← ContinuousLinearMap.one_def]
    | succ N ih =>
      simp only [← ContinuousLinearMap.one_def] at ih ⊢
      change (1 - L) * (∑ n ∈ Finset.range (N + 1), L ^ n) = 1 - L ^ (N + 1) ∧
        (∑ n ∈ Finset.range (N + 1), L ^ n) * (1 - L) = 1 - L ^ (N + 1)
      have ih1 : (1 - L) * (∑ n ∈ Finset.range N, L ^ n) = 1 - L ^ N := ih.1
      have ih2 : (∑ n ∈ Finset.range N, L ^ n) * (1 - L) = 1 - L ^ N := ih.2
      rw [Finset.sum_range_succ, mul_add, add_mul, ih1, ih2]
      exact ⟨by rw [sub_mul, one_mul, ← pow_succ']; abel,
        by rw [mul_sub, mul_one, ← pow_succ]; abel⟩
  have htend_S : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, L ^ n) atTop (𝓝 R) :=
    hR.tendsto_sum_nat
  have htend_rhs : Tendsto (fun N : ℕ ↦ ContinuousLinearMap.id ℝ X - L ^ N) atTop
      (𝓝 (ContinuousLinearMap.id ℝ X)) := by
    simpa using tendsto_const_nhds.sub hR.summable.tendsto_atTop_zero
  let I_sub_L := ContinuousLinearMap.id ℝ X - L
  have hleft : I_sub_L ∘L R = .id ℝ X :=
    tendsto_nhds_unique
      (((ContinuousLinearMap.compL ℝ X X X I_sub_L).continuous.tendsto R).comp htend_S)
      (htend_rhs.congr fun N ↦ (hgeom N).1.symm)
  have hright : R ∘L I_sub_L = .id ℝ X :=
    tendsto_nhds_unique
      ((((ContinuousLinearMap.compL ℝ X X X).flip I_sub_L).continuous.tendsto R).comp htend_S)
      (htend_rhs.congr fun N ↦ (hgeom N).2.symm)
  exact ContinuousLinearMap.IsInvertible.of_inverse hleft hright

/-- Unconditional Banach-space invertibility of $I - \mathrm{rlVolterraOpCLM}(K)$ on
$C([0, T], F)$ for every continuous operator kernel $K$ when $\alpha > 0$ and $T \ge 0$. -/
theorem isInvertible_id_sub_rlVolterraOpCLM {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (K : C(Icc 0 T, F →L[ℝ] F)) :
    (ContinuousLinearMap.id ℝ C(Icc 0 T, F) - rlVolterraOpCLM α T hα hT K).IsInvertible := by
  let X := C(Icc 0 T, F)
  let L := rlVolterraOpCLM α T hα hT K
  have hpt : ∀ (n : ℕ) (u : X) (t : Icc 0 T),
      ‖(L ^ n) u t‖ ≤ (‖K‖ * t.1 ^ α) ^ n / Real.Gamma (α * n + 1) * ‖u‖ := by
    intro n
    induction n with
    | zero => intro u t; simp [Real.Gamma_one, ContinuousMap.norm_coe_le_norm u t]
    | succ n ih =>
      intro u t
      have happ : (L ^ (n + 1)) u t = L ((L ^ n) u) t := by rw [pow_succ']; rfl
      rw [happ, rlVolterraOpCLM_apply]
      refine rlIntegral_iterated_step hα (norm_nonneg K) (norm_nonneg u) t.2.1 n fun x hx ↦ ?_
      have hx_mem : x ∈ Icc 0 T := ⟨hx.1.le, hx.2.le.trans t.2.2⟩
      let x' : Icc 0 T := Set.projIcc 0 T hT x
      have hx' : x'.1 = x := congr_arg Subtype.val (Set.projIcc_of_mem hT hx_mem)
      calc ‖K x' ((L ^ n) u x')‖ ≤ ‖K x'‖ * ‖(L ^ n) u x'‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖K‖ * ((‖K‖ * x'.1 ^ α) ^ n / Real.Gamma (α * n + 1) * ‖u‖) :=
            mul_le_mul (ContinuousMap.norm_coe_le_norm K x') (ih u x')
              (norm_nonneg _) (norm_nonneg K)
        _ = ‖K‖ * ((‖K‖ * x ^ α) ^ n / Real.Gamma (α * n + 1) * ‖u‖) := by rw [hx']
  have hnorm_pow : ∀ n : ℕ, ‖L ^ n‖ ≤ (‖K‖ * T ^ α) ^ n / Real.Gamma (α * n + 1) := by
    intro n
    have hGn : 0 < Real.Gamma (α * n + 1) := Real.Gamma_pos_of_pos (by positivity)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
      (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ (hpt n u t).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (norm_nonneg K) (Real.rpow_nonneg t.2.1 α))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.2.1 t.2.2 hα.le) (norm_nonneg K)) n)
        hGn.le) (norm_nonneg u)
  exact isInvertible_id_sub_of_summable_pow L
    ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_pow
      (Real.hasSum_mittagLeffler hα 1 (‖K‖ * T ^ α)).summable).of_norm)

/-- Joint $C^\infty$ smoothness of the linear Riemann–Liouville Volterra resolvent
$(K, g) \mapsto (I - \mathrm{rlVolterraOpCLM}(K))^{-1}(g)$ on $C([0, T], F)$. -/
theorem contDiff_rlVolterraInverse {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω)
      (fun p : C(Icc 0 T, F →L[ℝ] F) × C(Icc 0 T, F) ↦
        (ContinuousLinearMap.id ℝ C(Icc 0 T, F) - rlVolterraOpCLM α T hα hT p.1).inverse p.2) := by
  let P := C(Icc 0 T, F →L[ℝ] F) × C(Icc 0 T, F)
  let X := C(Icc 0 T, F)
  let H : P × X → X := fun q ↦ q.2 - q.1.2 - rlVolterraOpCLM α T hα hT q.1.1 q.2
  have hH : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) H := by dsimp [P, H]; fun_prop
  rw [contDiff_iff_contDiffAt]
  intro p₀
  let L₀ := ContinuousLinearMap.id ℝ X - rlVolterraOpCLM α T hα hT p₀.1
  have hL₀ : L₀.IsInvertible := isInvertible_id_sub_rlVolterraOpCLM hα hT p₀.1
  let u₀ : X := L₀.inverse p₀.2
  have hHu₀ : H (p₀, u₀) = 0 := by
    have h := hL₀.self_apply_inverse p₀.2
    dsimp only [H, u₀]
    rw [sub_sub, add_comm p₀.2, ← sub_sub]
    change L₀ (L₀.inverse p₀.2) - p₀.2 = 0
    rw [h, sub_self]
  have hp_ne0 : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  have hdf : fderiv ℝ H (p₀, u₀) ∘L .inr ℝ P X = L₀ := by
    have hcomp : HasFDerivAt (fun u ↦ H (p₀, u)) (fderiv ℝ H (p₀, u₀) ∘L .inr ℝ P X) u₀ :=
      ((hH.contDiffAt (x := (p₀, u₀))).differentiableAt hp_ne0).hasFDerivAt.comp u₀
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p₀ u₀)
    have hexp : HasFDerivAt (fun u ↦ H (p₀, u)) L₀ u₀ :=
      (L₀.hasFDerivAt.sub_const p₀.2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by
          change u - p₀.2 - rlVolterraOpCLM α T hα hT p₀.1 u =
            (u - rlVolterraOpCLM α T hα hT p₀.1 u) - p₀.2
          abel)
    exact hcomp.unique hexp
  have hinv : (fderiv ℝ H (p₀, u₀) ∘L .inr ℝ P X).IsInvertible := hdf ▸ hL₀
  have hcdf : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) H (p₀, u₀) := hH.contDiffAt
  refine (hcdf.contDiffAt_implicitFunction hp_ne0 hinv).congr_of_eventuallyEq ?_
  filter_upwards [hcdf.eventually_apply_implicitFunction hp_ne0 hinv] with p hp
  rw [hHu₀] at hp
  have hp' : (ContinuousLinearMap.id ℝ X - rlVolterraOpCLM α T hα hT p.1)
      (hcdf.implicitFunction hp_ne0 hinv p) = p.2 := by
    change hcdf.implicitFunction hp_ne0 hinv p - p.2 -
      rlVolterraOpCLM α T hα hT p.1 (hcdf.implicitFunction hp_ne0 hinv p) = 0 at hp
    exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hp))
  exact ((isInvertible_id_sub_rlVolterraOpCLM hα hT p.1).inverse_apply_eq.mpr hp'.symm)

/-- Canonical solution $\Phi : \mathbb{R} \to \mathbb{R}^{m \times m}$ of the linear matrix
Volterra fractional variational equation $\Phi(t) = I + I_{0^+}^\alpha(A \Phi)(t)$ on $[0, T]$,
defaulting to $1$ when no solution exists. -/
noncomputable def linearVariationalMatrix {m : ℕ} (α T : ℝ)
    (A : ℝ → Matrix (Fin m) (Fin m) ℝ) : ℝ → Matrix (Fin m) (Fin m) ℝ :=
  @dite _ (∃ Φ, IsLinearVolterraVariationalSolution α T A Φ) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ _ ↦ 1)

/-- Definitional unfolding of `linearVariationalMatrix`. -/
lemma linearVariationalMatrix_def {m : ℕ} (α T : ℝ) (A : ℝ → Matrix (Fin m) (Fin m) ℝ) :
    linearVariationalMatrix α T A =
      @dite _ (∃ Φ, IsLinearVolterraVariationalSolution α T A Φ) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ _ ↦ 1) := by rfl

@[simp, grind =] theorem linearVariationalMatrix_zero {m : ℕ} {α T : ℝ}
    (A : ℝ → Matrix (Fin m) (Fin m) ℝ) (hT : 0 ≤ T) :
    linearVariationalMatrix α T A 0 = 1 := by
  rw [linearVariationalMatrix_def]
  split_ifs with h
  · simpa using (isLinearVolterraVariationalSolution_iff.mp h.choose_spec).2 0 ⟨le_rfl, hT⟩
  · rfl

/-- Global existence and uniqueness on $[0, T]$ for the linear matrix Volterra variational
equation when $\alpha > 0$, $T \ge 0$, and $A$ is continuous on $[0, T]$. -/
theorem existsUnique_linearVolterraVariationalSolution {m : ℕ} {α T : ℝ}
    {A : ℝ → Matrix (Fin m) (Fin m) ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) :
    IsLinearVolterraVariationalSolution α T A (linearVariationalMatrix α T A) ∧
      ∀ Φ, IsLinearVolterraVariationalSolution α T A Φ →
        EqOn Φ (linearVariationalMatrix α T A) (Icc 0 T) := by
  let E := EuclideanSpace ℝ (Fin m)
  let F := E →L[ℝ] E
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let K : C(Icc 0 T, F →L[ℝ] F) :=
    ⟨fun s ↦ ContinuousLinearMap.compL ℝ E E E (e (A s.1)),
      (ContinuousLinearMap.compL ℝ E E E).continuous.comp
        (Matrix.continuous_toEuclideanCLM.comp
          (hA.comp_continuous continuous_subtype_val fun s ↦ s.2))⟩
  have hinv := isInvertible_id_sub_rlVolterraOpCLM hα hT K
  let Ψ := (ContinuousLinearMap.id ℝ C(Icc 0 T, F) - rlVolterraOpCLM α T hα hT K).inverse
    (ContinuousMap.const (Icc 0 T) 1)
  let ΦStar : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t ↦ e.symm (Ψ (Set.projIcc 0 T hT t))
  have hΨ_fp : Ψ - rlVolterraOpCLM α T hα hT K Ψ = ContinuousMap.const (Icc 0 T) 1 :=
    hinv.self_apply_inverse (ContinuousMap.const (Icc 0 T) 1)
  have hΦStar_sol : IsLinearVolterraVariationalSolution α T A ΦStar := by
    rw [isLinearVolterraVariationalSolution_iff]
    have hcont : Continuous ΦStar :=
      Matrix.continuous_toEuclideanCLM_symm.comp (Ψ.continuous.comp (continuous_projIcc (h := hT)))
    refine ⟨hcont.continuousOn, fun t ht ↦ ?_⟩
    apply EquivLike.injective e
    dsimp only [ΦStar]
    rw [StarAlgEquiv.apply_symm_apply, Set.projIcc_of_mem hT ht, map_add, map_one]
    have hG_cont : ContinuousOn (fun x ↦ A x * ΦStar x) (Icc 0 t) :=
      (hA.mono (Icc_subset_Icc_right ht.2)).mul hcont.continuousOn
    have hG_int : ∀ i j : Fin m,
        RiemannLiouvilleIntegrable α 0 (fun x ↦ (A x * ΦStar x) i j) t := fun i j ↦
      ContinuousOn.riemannLiouvilleIntegrable hα
        (by
          have hp : Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j :=
            (continuous_apply j).comp (continuous_apply i)
          exact hp.continuousOn.comp hG_cont (mapsTo_image _ _))
    rw [toEuclideanCLM_matrixRLIntegral hG_int]
    have hpt := ContinuousMap.congr_fun hΨ_fp ⟨t, ht⟩
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, rlVolterraOpCLM_apply] at hpt
    rw [sub_eq_iff_eq_add.mp hpt]
    congr 1
    refine riemannLiouvilleIntegral_congr fun x hx ↦ ?_
    have hx_mem : x ∈ Icc 0 T := ⟨hx.1.le, hx.2.le.trans ht.2⟩
    rw [Set.projIcc_of_mem hT hx_mem]
    change (ContinuousLinearMap.compL ℝ E E E (e (A x))) (Ψ ⟨x, hx_mem⟩) =
      e (A x * e.symm (Ψ (Set.projIcc 0 T hT x)))
    rw [Set.projIcc_of_mem hT hx_mem, ContinuousLinearMap.compL_apply, map_mul,
      e.apply_symm_apply]
    rfl
  have huniq : ∀ Φ, IsLinearVolterraVariationalSolution α T A Φ → EqOn Φ ΦStar (Icc 0 T) := by
    intro Φ hΦ
    rw [isLinearVolterraVariationalSolution_iff] at hΦ
    rcases hΦ with ⟨hΦ_cont, hΦ_eq⟩
    let Ψ₂ : C(Icc 0 T, F) := ⟨fun s ↦ e (Φ s.1),
      Matrix.continuous_toEuclideanCLM.comp
        (hΦ_cont.comp_continuous continuous_subtype_val fun s ↦ s.2)⟩
    have hΨ₂_fp : (ContinuousLinearMap.id ℝ C(Icc 0 T, F) - rlVolterraOpCLM α T hα hT K) Ψ₂ =
        ContinuousMap.const (Icc 0 T) 1 := by
      apply ContinuousMap.ext; rintro ⟨t, ht⟩
      change e (Φ t) - rlVolterraOpCLM α T hα hT K Ψ₂ ⟨t, ht⟩ = 1
      rw [rlVolterraOpCLM_apply]
      have hG_cont : ContinuousOn (fun x ↦ A x * Φ x) (Icc 0 t) :=
        (hA.mono (Icc_subset_Icc_right ht.2)).mul (hΦ_cont.mono (Icc_subset_Icc_right ht.2))
      have hG_int : ∀ i j : Fin m,
          RiemannLiouvilleIntegrable α 0 (fun x ↦ (A x * Φ x) i j) t := fun i j ↦
        ContinuousOn.riemannLiouvilleIntegrable hα
          (by
            have hp : Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j :=
              (continuous_apply j).comp (continuous_apply i)
            exact hp.continuousOn.comp hG_cont (mapsTo_image _ _))
      have ht_eq := congr_arg e (hΦ_eq t ht)
      rw [map_add, map_one, toEuclideanCLM_matrixRLIntegral hG_int] at ht_eq
      have hcongr : riemannLiouvilleIntegral α 0
          (fun x ↦ K (Set.projIcc 0 T hT x) (Ψ₂ (Set.projIcc 0 T hT x))) t =
          riemannLiouvilleIntegral α 0 (fun x ↦ e (A x * Φ x)) t := by
        refine riemannLiouvilleIntegral_congr fun x hx ↦ ?_
        have hx_mem : x ∈ Icc 0 T := ⟨hx.1.le, hx.2.le.trans ht.2⟩
        rw [Set.projIcc_of_mem hT hx_mem]
        change (e (A x)).comp (e (Φ x)) = e (A x * Φ x)
        rw [map_mul]; rfl
      dsimp only [e] at hcongr ⊢
      rw [hcongr, ht_eq, add_sub_cancel_right]
    have hΨ_eq : Ψ₂ = Ψ := (hinv.inverse_apply_eq.mpr hΨ₂_fp.symm).symm
    intro t ht
    have hpt := congr_arg e.symm (ContinuousMap.congr_fun hΨ_eq ⟨t, ht⟩)
    change e.symm (e (Φ t)) = e.symm (Ψ ⟨t, ht⟩) at hpt
    rw [e.symm_apply_apply] at hpt
    dsimp only [ΦStar]
    rw [hpt, Set.projIcc_of_mem hT ht]
  have hex : ∃ Φ, IsLinearVolterraVariationalSolution α T A Φ := ⟨ΦStar, hΦStar_sol⟩
  have hlin_sol : IsLinearVolterraVariationalSolution α T A (linearVariationalMatrix α T A) := by
    rw [linearVariationalMatrix_def, dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  exact ⟨hlin_sol, fun Φ hΦ t ht ↦
    (huniq Φ hΦ ht).trans (huniq (linearVariationalMatrix α T A) hlin_sol ht).symm⟩

/-- Canonical solution $y : \mathbb{R} \to \mathbb{R}^m$ of the non-autonomous affine-linear
Abel–Volterra fractional integral equation $y(t) = \rho_0 + I_{0^+}^\alpha(A y + b)(t)$ on
$[0, T]$, defaulting to $\rho_0$ when no solution exists. -/
noncomputable def nonautoLinearFlow {m : ℕ} (α T : ℝ)
    (A : ℝ → Matrix (Fin m) (Fin m) ℝ) (b : ℝ → EuclideanSpace ℝ (Fin m))
    (ρ₀ : EuclideanSpace ℝ (Fin m)) : ℝ → EuclideanSpace ℝ (Fin m) :=
  @dite _ (∃ y, IsNonautoVolterraIVPSolution α T (linearField A b) ρ₀ y)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ _ ↦ ρ₀)

/-- Definitional unfolding of `nonautoLinearFlow`. -/
lemma nonautoLinearFlow_def {m : ℕ} (α T : ℝ) (A : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin m)) (ρ₀ : EuclideanSpace ℝ (Fin m)) :
    nonautoLinearFlow α T A b ρ₀ =
      @dite _ (∃ y, IsNonautoVolterraIVPSolution α T (linearField A b) ρ₀ y)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ _ ↦ ρ₀) := by rfl

@[simp, grind =] theorem nonautoLinearFlow_zero {m : ℕ} {α T : ℝ}
    (A : ℝ → Matrix (Fin m) (Fin m) ℝ) (b : ℝ → EuclideanSpace ℝ (Fin m))
    (ρ₀ : EuclideanSpace ℝ (Fin m)) (hT : 0 ≤ T) :
    nonautoLinearFlow α T A b ρ₀ 0 = ρ₀ := by
  rw [nonautoLinearFlow_def]
  split_ifs with h
  · simpa using (isNonautoVolterraIVPSolution_iff.mp h.choose_spec).2 0 ⟨le_rfl, hT⟩
  · rfl

/-- Global existence and uniqueness on $[0, T]$ for the non-autonomous affine-linear Volterra
initial value problem when $\alpha > 0$, $T \ge 0$, and $A, b$ are continuous on $[0, T]$. -/
theorem existsUnique_nonautoLinearVolterraIVPSolution {m : ℕ} {α T : ℝ}
    {A : ℝ → Matrix (Fin m) (Fin m) ℝ} {b : ℝ → EuclideanSpace ℝ (Fin m)}
    (ρ₀ : EuclideanSpace ℝ (Fin m)) (hα : 0 < α) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T)) :
    IsNonautoVolterraIVPSolution α T (linearField A b) ρ₀ (nonautoLinearFlow α T A b ρ₀) ∧
      ∀ y, IsNonautoVolterraIVPSolution α T (linearField A b) ρ₀ y →
        EqOn y (nonautoLinearFlow α T A b ρ₀) (Icc 0 T) := by
  let E := EuclideanSpace ℝ (Fin m)
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let K : C(Icc 0 T, E →L[ℝ] E) :=
    ⟨fun s ↦ e (A s.1), Matrix.continuous_toEuclideanCLM.comp
      (hA.comp_continuous continuous_subtype_val fun s ↦ s.2)⟩
  let bC : C(Icc 0 T, E) := ⟨fun s ↦ b s.1, hb.comp_continuous continuous_subtype_val fun s ↦ s.2⟩
  have hinv := isInvertible_id_sub_rlVolterraOpCLM hα hT K
  let rhs : C(Icc 0 T, E) := ContinuousMap.const (Icc 0 T) ρ₀ + rlIntegralCLM α T hα hT bC
  let yC := (ContinuousLinearMap.id ℝ C(Icc 0 T, E) - rlVolterraOpCLM α T hα hT K).inverse rhs
  let yStar : ℝ → E := fun t ↦ yC (Set.projIcc 0 T hT t)
  have hy_fp : yC - rlVolterraOpCLM α T hα hT K yC = rhs := hinv.self_apply_inverse rhs
  have hyStar_sol : IsNonautoVolterraIVPSolution α T (linearField A b) ρ₀ yStar := by
    rw [isNonautoVolterraIVPSolution_iff]
    have hcont : Continuous yStar := yC.continuous.comp (continuous_projIcc (h := hT))
    refine ⟨hcont.continuousOn, fun t ht ↦ ?_⟩
    have hpt := ContinuousMap.congr_fun hy_fp ⟨t, ht⟩
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.const_apply,
      rlVolterraOpCLM_apply, rlIntegralCLM_apply, rhs] at hpt
    dsimp only [yStar]
    rw [Set.projIcc_of_mem hT ht, sub_eq_iff_eq_add.mp hpt, add_assoc]
    congr 1
    have hintA : RiemannLiouvilleIntegrable α 0 (fun x ↦ e (A x) (yStar x)) t :=
      ContinuousOn.riemannLiouvilleIntegrable hα
        ((Matrix.continuous_toEuclideanCLM.continuousOn.comp
          (hA.mono (Icc_subset_Icc_right ht.2)) (mapsTo_image _ _)).clm_apply hcont.continuousOn)
    have hintb : RiemannLiouvilleIntegrable α 0 b t :=
      ContinuousOn.riemannLiouvilleIntegrable hα (hb.mono (Icc_subset_Icc_right ht.2))
    have hcA : riemannLiouvilleIntegral α 0
        (fun x ↦ K (Set.projIcc 0 T hT x) (yC (Set.projIcc 0 T hT x))) t =
        riemannLiouvilleIntegral α 0 (fun x ↦ e (A x) (yStar x)) t :=
      riemannLiouvilleIntegral_congr fun x hx ↦ by
        dsimp only [yStar]
        rw [Set.projIcc_of_mem hT ⟨hx.1.le, hx.2.le.trans ht.2⟩]; rfl
    have hcb : riemannLiouvilleIntegral α 0 (fun x ↦ bC (Set.projIcc 0 T hT x)) t =
        riemannLiouvilleIntegral α 0 b t :=
      riemannLiouvilleIntegral_congr fun x hx ↦ by
        rw [Set.projIcc_of_mem hT ⟨hx.1.le, hx.2.le.trans ht.2⟩]; rfl
    rw [hcA, hcb, add_comm (riemannLiouvilleIntegral α 0 b t),
      ← riemannLiouvilleIntegral_add hintA hintb]
    exact riemannLiouvilleIntegral_congr fun x _ ↦ (linearField_apply A b x (yStar x)).symm
  have huniq : ∀ y, IsNonautoVolterraIVPSolution α T (linearField A b) ρ₀ y →
      EqOn y yStar (Icc 0 T) := by
    intro y hy
    rw [isNonautoVolterraIVPSolution_iff] at hy
    rcases hy with ⟨hy_cont, hy_eq⟩
    let y₂ : C(Icc 0 T, E) := ⟨fun s ↦ y s.1,
      hy_cont.comp_continuous continuous_subtype_val fun s ↦ s.2⟩
    have hy₂_fp : (ContinuousLinearMap.id ℝ C(Icc 0 T, E) - rlVolterraOpCLM α T hα hT K) y₂ =
        rhs := by
      apply ContinuousMap.ext; rintro ⟨t, ht⟩
      change y t - rlVolterraOpCLM α T hα hT K y₂ ⟨t, ht⟩ =
        ρ₀ + rlIntegralCLM α T hα hT bC ⟨t, ht⟩
      rw [rlVolterraOpCLM_apply, rlIntegralCLM_apply]
      have hintA : RiemannLiouvilleIntegrable α 0 (fun x ↦ e (A x) (y x)) t :=
        ContinuousOn.riemannLiouvilleIntegrable hα
          ((Matrix.continuous_toEuclideanCLM.continuousOn.comp
            (hA.mono (Icc_subset_Icc_right ht.2)) (mapsTo_image _ _)).clm_apply
              (hy_cont.mono (Icc_subset_Icc_right ht.2)))
      have hintb : RiemannLiouvilleIntegrable α 0 b t :=
        ContinuousOn.riemannLiouvilleIntegrable hα (hb.mono (Icc_subset_Icc_right ht.2))
      have hcA : riemannLiouvilleIntegral α 0
          (fun x ↦ K (Set.projIcc 0 T hT x) (y₂ (Set.projIcc 0 T hT x))) t =
          riemannLiouvilleIntegral α 0 (fun x ↦ e (A x) (y x)) t :=
        riemannLiouvilleIntegral_congr fun x hx ↦ by
          rw [Set.projIcc_of_mem hT ⟨hx.1.le, hx.2.le.trans ht.2⟩]; rfl
      have hcb : riemannLiouvilleIntegral α 0 (fun x ↦ bC (Set.projIcc 0 T hT x)) t =
          riemannLiouvilleIntegral α 0 b t :=
        riemannLiouvilleIntegral_congr fun x hx ↦ by
          rw [Set.projIcc_of_mem hT ⟨hx.1.le, hx.2.le.trans ht.2⟩]; rfl
      have ht_eq := hy_eq t ht
      have hsplit : riemannLiouvilleIntegral α 0 (fun x ↦ linearField A b x (y x)) t =
          riemannLiouvilleIntegral α 0 (fun x ↦ e (A x) (y x)) t +
            riemannLiouvilleIntegral α 0 b t :=
        (riemannLiouvilleIntegral_congr fun x _ ↦ linearField_apply A b x (y x)).trans
          (riemannLiouvilleIntegral_add hintA hintb)
      rw [hcA, hcb, ht_eq, hsplit]; abel
    have hy_eq_C : y₂ = yC := (hinv.inverse_apply_eq.mpr hy₂_fp.symm).symm
    intro t ht
    have hpt := ContinuousMap.congr_fun hy_eq_C ⟨t, ht⟩
    change y t = yC ⟨t, ht⟩ at hpt
    dsimp only [yStar]
    rw [hpt, Set.projIcc_of_mem hT ht]
  have hex : ∃ y, IsNonautoVolterraIVPSolution α T (linearField A b) ρ₀ y := ⟨yStar, hyStar_sol⟩
  have hflow_sol : IsNonautoVolterraIVPSolution α T (linearField A b) ρ₀
      (nonautoLinearFlow α T A b ρ₀) := by
    rw [nonautoLinearFlow_def, dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec
  exact ⟨hflow_sol, fun y hy t ht ↦
    (huniq y hy ht).trans (huniq (nonautoLinearFlow α T A b ρ₀) hflow_sol ht).symm⟩

/-- Exact linear superposition identity $y(t, \rho_1) - y(t, \rho_2) = \Phi(t)(\rho_1 - \rho_2)$
for `nonautoLinearFlow` and `linearVariationalMatrix` on $[0, T]$ when $A$ and $b$ are continuous.
-/
theorem nonautoLinearFlow_sub_eq_linearVariationalMatrix {m : ℕ} {α T t : ℝ}
    {A : ℝ → Matrix (Fin m) (Fin m) ℝ} {b : ℝ → EuclideanSpace ℝ (Fin m)}
    (ρ₁ ρ₂ : EuclideanSpace ℝ (Fin m)) (hα : 0 < α) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    nonautoLinearFlow α T A b ρ₁ t - nonautoLinearFlow α T A b ρ₂ t =
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (linearVariationalMatrix α T A t) (ρ₁ - ρ₂) := by
  let E := EuclideanSpace ℝ (Fin m)
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let v : E := ρ₁ - ρ₂
  let y₂ := nonautoLinearFlow α T A b ρ₂
  let Φ := linearVariationalMatrix α T A
  obtain ⟨hy₂_cont, hy₂_eq⟩ := isNonautoVolterraIVPSolution_iff.mp
    (existsUnique_nonautoLinearVolterraIVPSolution ρ₂ hα hT hA hb).1
  obtain ⟨hΦ_cont, hΦ_eq⟩ := isLinearVolterraVariationalSolution_iff.mp
    (existsUnique_linearVolterraVariationalSolution hα hT hA).1
  let z : ℝ → E := fun s ↦ y₂ s + e (Φ s) v
  have heΦ_cont : ContinuousOn (fun s ↦ e (Φ s) v) (Icc 0 T) :=
    ((ContinuousLinearMap.apply ℝ E v).continuous.comp Matrix.continuous_toEuclideanCLM)
      |>.comp_continuousOn hΦ_cont
  have hz_sol : IsNonautoVolterraIVPSolution α T (linearField A b) ρ₁ z := by
    rw [isNonautoVolterraIVPSolution_iff]
    refine ⟨hy₂_cont.add heΦ_cont, fun s hs ↦ ?_⟩
    have hG_cont : ContinuousOn (fun x ↦ A x * Φ x) (Icc 0 s) :=
      (hA.mono (Icc_subset_Icc_right hs.2)).mul (hΦ_cont.mono (Icc_subset_Icc_right hs.2))
    have hG_int : ∀ i j : Fin m, RiemannLiouvilleIntegrable α 0 (fun x ↦ (A x * Φ x) i j) s :=
      fun i j ↦ ContinuousOn.riemannLiouvilleIntegrable hα
        (by
          have hp : Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j :=
            (continuous_apply j).comp (continuous_apply i)
          exact hp.continuousOn.comp hG_cont (mapsTo_image _ _))
    have hΦv_eq : e (Φ s) v = v + riemannLiouvilleIntegral α 0 (fun x ↦ e (A x) (e (Φ x) v)) s := by
      have h1 := congr_arg (fun M ↦ e M v) (hΦ_eq s hs)
      simp only [map_add, map_one, add_apply, one_apply_eq_self] at h1
      dsimp only [Φ] at hG_int ⊢
      rw [h1, toEuclideanCLM_matrixRLIntegral hG_int]
      congr 1
      change ContinuousLinearMap.apply ℝ E v (riemannLiouvilleIntegral α 0 _ s) = _
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
        ← (ContinuousLinearMap.apply ℝ E v).integral_comp_comm
          (riemannLiouvilleIntegrable_iff.mp (riemannLiouvilleIntegrable_toEuclideanCLM hG_int))]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
        simp only [map_smul, ContinuousLinearMap.apply_apply, map_mul]
        rfl
    have hlin_cont : ContinuousOn (fun x ↦ linearField A b x (y₂ x)) (Icc 0 s) :=
      (((Matrix.continuous_toEuclideanCLM.continuousOn.comp
        (hA.mono (Icc_subset_Icc_right hs.2)) (mapsTo_image _ _)).clm_apply
          (hy₂_cont.mono (Icc_subset_Icc_right hs.2))).add
        (hb.mono (Icc_subset_Icc_right hs.2))).congr
        fun x _ ↦ linearField_apply A b x (y₂ x)
    have hint_y₂ : RiemannLiouvilleIntegrable α 0 (fun x ↦ linearField A b x (y₂ x)) s :=
      ContinuousOn.riemannLiouvilleIntegrable hα hlin_cont
    have hint_Φv : RiemannLiouvilleIntegrable α 0 (fun x ↦ e (A x) (e (Φ x) v)) s :=
      ContinuousOn.riemannLiouvilleIntegrable hα
        ((Matrix.continuous_toEuclideanCLM.continuousOn.comp
          (hA.mono (Icc_subset_Icc_right hs.2)) (mapsTo_image _ _)).clm_apply
            (heΦ_cont.mono (Icc_subset_Icc_right hs.2)))
    have hy₂_s : y₂ s = ρ₂ + riemannLiouvilleIntegral α 0 (fun x ↦ linearField A b x (y₂ x)) s :=
      hy₂_eq s hs
    dsimp only [z]
    rw [hy₂_s, hΦv_eq]
    have hsum_int : riemannLiouvilleIntegral α 0 (fun x ↦ linearField A b x (z x)) s =
        riemannLiouvilleIntegral α 0 (fun x ↦ linearField A b x (y₂ x)) s +
          riemannLiouvilleIntegral α 0 (fun x ↦ e (A x) (e (Φ x) v)) s := by
      rw [← riemannLiouvilleIntegral_add hint_y₂ hint_Φv]
      refine riemannLiouvilleIntegral_congr fun x _ ↦ ?_
      simp only [z, e, linearField_apply, map_add, Pi.add_apply]; abel
    dsimp only [z] at hsum_int
    rw [hsum_int]; dsimp only [v]; abel
  have hz_eq := (existsUnique_nonautoLinearVolterraIVPSolution ρ₁ hα hT hA hb).2 z hz_sol ht
  dsimp only [z, y₂] at hz_eq
  rw [← hz_eq]; abel

end Papers.arxiv_2312_08516
