module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jong Gwang Kim, "A New Lagrangian-Based
   First-Order Method for Nonconvex Constrained Optimization", arXiv:2305.05009,
   https://arxiv.org/abs/2305.05009. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2305_05009.PLagrangian

/-!
# Proximal-Perturbed Lagrangian Alternating Direction Algorithm

Formalization of Section 3 of Jong Gwang Kim, *A New Lagrangian-Based First-Order Method for
Nonconvex Constrained Optimization* (`arXiv:2305.05009`): the proximal linearized approximation
`approxPLagrangian`, the equivalence between its constrained minimization and projected gradient
descent, Algorithm 1 (`pLagStep`, `pLagIter`), step characterizations (`mu`, `λ`, `z`), and
boundedness of the auxiliary dual sequence `{μ_k}` (Lemma 1).

## Main declarations

- `Papers.«arxiv-2305.05009».approxPLagrangian`: proximal linearized approximation of
  `pLagrangian` in `x` around `y`.
- `Papers.«arxiv-2305.05009».isMinOn_approxPLagrangian_iff_metricProj`: equivalence between
  projected gradient descent and minimizing `approxPLagrangian` over `X`.
- `Papers.«arxiv-2305.05009».PLagState`, `Papers.«arxiv-2305.05009».gammaStep`,
  `Papers.«arxiv-2305.05009».pLagStep`, `Papers.«arxiv-2305.05009».pLagIter`:
  Algorithm 1 state and iterate sequence.
- `Papers.«arxiv-2305.05009».norm_muIter_le`,
  `Papers.«arxiv-2305.05009».isBounded_range_muIter`: Lemma 1 (`lem_boundness_art_dual`),
  boundedness of `{μ_k}`.

## Source correspondence

- `\label{eq:approx_AL}` and `\label{eq:x_update}`: `approxPLagrangian`,
  `isMinOn_approxPLagrangian_iff_metricProj`.
- `\label{algorithm1}`, `\label{eq:mu_update}`, `\label{eq:gamma_update}`,
  `\label{eq:lambda_update}`, `\label{eq:z_update}`: `PLagState`, `gammaStep`, `pLagStep`,
  `pLagIter`, `muIter_succ_eq_grad_mu`, `lamIter_succ_isMaxOn`, `zIter_succ_isMinOn`.
- `\label{lem_boundness_art_dual}`: `norm_muIter_sub_init_le`, `norm_muIter_le`,
  `isBounded_range_muIter`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace RealInnerProductSpace BigOperators

namespace Papers.arxiv_2305_05009

/-! ### 1. Proximal Linearized Approximation and Projected Gradient Equivalence -/

section ApproxLagrangian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Proximal linearized approximation of `pLagrangian` in `x` at `y`:
`L̂_β(x, z, λ, μ; y) = L_β(y, z, λ, μ) + ⟪∇_x L_β(y, z, λ, μ), x - y⟫ + (η / 2) * ‖x - y‖ ^ 2`. -/
noncomputable def approxPLagrangian (f : E → ℝ) (c : E → F) (α β η : ℝ)
    (y : E) (z lam mu : F) (x : E) : ℝ :=
  pLagrangian f c α β y z lam mu +
    ⟪gradient (fun w ↦ pLagrangian f c α β w z lam mu) y, x - y⟫_ℝ +
    (η / 2) * ‖x - y‖ ^ 2

/-- Definitional unfolding of `approxPLagrangian`. -/
theorem approxPLagrangian_def (f : E → ℝ) (c : E → F) (α β η : ℝ)
    (y : E) (z lam mu : F) (x : E) :
    approxPLagrangian f c α β η y z lam mu x =
      pLagrangian f c α β y z lam mu +
        ⟪gradient (fun w ↦ pLagrangian f c α β w z lam mu) y, x - y⟫_ℝ +
        (η / 2) * ‖x - y‖ ^ 2 := rfl

/-- Evaluation at `x = y` recovers `pLagrangian`. -/
@[simp, grind =]
theorem approxPLagrangian_self (f : E → ℝ) (c : E → F) (α β η : ℝ)
    (y : E) (z lam mu : F) :
    approxPLagrangian f c α β η y z lam mu y = pLagrangian f c α β y z lam mu := by
  simp [approxPLagrangian_def]

/-- Completing the square for `approxPLagrangian`:
`L̂_β(x, z, λ, μ; y) = L_β(y, z, λ, μ) - (2 * η)⁻¹ * ‖g‖ ^ 2 + (η / 2) * ‖x - (y - η⁻¹ • g)‖ ^ 2`
for `η ≠ 0`, where `g = ∇_x L_β(y, z, λ, μ)`. -/
theorem approxPLagrangian_eq_sq (f : E → ℝ) (c : E → F) (α β : ℝ) {η : ℝ} (hη : η ≠ 0)
    (y : E) (z lam mu : F) (x : E) :
    let g := gradient (fun w ↦ pLagrangian f c α β w z lam mu) y
    approxPLagrangian f c α β η y z lam mu x =
      pLagrangian f c α β y z lam mu - (2 * η)⁻¹ * ‖g‖ ^ 2 +
        (η / 2) * ‖x - (y - η⁻¹ • g)‖ ^ 2 := by
  intro g
  have hdiff : x - (y - η⁻¹ • g) = (x - y) + η⁻¹ • g := by abel
  have hcomm : ⟪x - y, g⟫_ℝ = ⟪g, x - y⟫_ℝ := real_inner_comm g (x - y)
  rw [approxPLagrangian_def, hdiff, norm_add_sq_real, real_inner_smul_right, hcomm,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hη]
  ring

/-- Equivalence between `x = P_X[y - η⁻¹ • ∇_x L_β(y, z, λ, μ)]` and `x ∈ X` minimizing
`approxPLagrangian` over `X` (when `X` is nonempty, closed, convex and `0 < η`). -/
theorem isMinOn_approxPLagrangian_iff_metricProj {X : Set E} (hne : X.Nonempty)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (f : E → ℝ) (c : E → F) (α β : ℝ)
    {η : ℝ} (hη : 0 < η) (y : E) (z lam mu : F) (x : E) :
    (x ∈ X ∧ IsMinOn (approxPLagrangian f c α β η y z lam mu) X x) ↔
      x = Optimization.metricProj X
        (y - η⁻¹ • gradient (fun w ↦ pLagrangian f c α β w z lam mu) y) := by
  set g := gradient (fun w ↦ pLagrangian f c α β w z lam mu) y
  set u := y - η⁻¹ • g
  set p := Optimization.metricProj X u
  constructor
  · rintro ⟨hx, hmin⟩
    have hp_mem : p ∈ X := Optimization.metricProj_mem hne hclosed hconv u
    have hle : approxPLagrangian f c α β η y z lam mu x ≤
        approxPLagrangian f c α β η y z lam mu p := hmin hp_mem
    rw [approxPLagrangian_eq_sq f c α β hη.ne' y z lam mu x,
      approxPLagrangian_eq_sq f c α β hη.ne' y z lam mu p] at hle
    have hsq : ‖x - u‖ ^ 2 ≤ ‖p - u‖ ^ 2 := by nlinarith
    have hvi : ⟪u - p, x - p⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero hne hclosed hconv u hx
    have hexp : ‖x - u‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, u - p⟫_ℝ + ‖u - p‖ ^ 2 := by
      have hxup : x - u = (x - p) - (u - p) := by abel
      rw [hxup, norm_sub_sq_real]
    have hcomm : ⟪x - p, u - p⟫_ℝ ≤ 0 := by rw [real_inner_comm]; exact hvi
    have hup : ‖u - p‖ ^ 2 = ‖p - u‖ ^ 2 := by rw [norm_sub_rev]
    have hx_sub_p : ‖x - p‖ ^ 2 ≤ 0 := by linarith
    have hnorm0 : ‖x - p‖ = 0 := by nlinarith [norm_nonneg (x - p)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · intro hx_eq
    rw [hx_eq]
    refine ⟨Optimization.metricProj_mem hne hclosed hconv u, fun w hw ↦ ?_⟩
    have hle_approx : approxPLagrangian f c α β η y z lam mu p ≤
        approxPLagrangian f c α β η y z lam mu w := by
      rw [approxPLagrangian_eq_sq f c α β hη.ne' y z lam mu p,
        approxPLagrangian_eq_sq f c α β hη.ne' y z lam mu w]
      have hvi : ⟪u - p, w - p⟫_ℝ ≤ 0 :=
        Optimization.inner_sub_metricProj_le_zero hne hclosed hconv u hw
      have hcomm : ⟪w - p, u - p⟫_ℝ ≤ 0 := by rw [real_inner_comm]; exact hvi
      have hexp : ‖w - u‖ ^ 2 = ‖w - p‖ ^ 2 - 2 * ⟪w - p, u - p⟫_ℝ + ‖u - p‖ ^ 2 := by
        have hwup : w - u = (w - p) - (u - p) := by abel
        rw [hwup, norm_sub_sq_real]
      have hup : ‖u - p‖ ^ 2 = ‖p - u‖ ^ 2 := by rw [norm_sub_rev]
      have hsq : ‖p - u‖ ^ 2 ≤ ‖w - u‖ ^ 2 := by nlinarith [sq_nonneg ‖w - p‖]
      nlinarith
    exact hle_approx

/-- Variational descent bound at the projected update `xNext = P_X[y - η⁻¹ • ∇_x L_β(y, z, λ, μ)]`
whenever `y ∈ X` and `0 < η`:
`⟪∇_x L_β(y, z, λ, μ), xNext - y⟫ ≤ -(η / 2) * ‖xNext - y‖ ^ 2`. -/
theorem inner_grad_pLagrangian_metricProj_le {X : Set E} (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (f : E → ℝ) (c : E → F) (α β : ℝ) {η : ℝ} (hη : 0 < η)
    {y : E} (hy : y ∈ X) (z lam mu : F) :
    let g := gradient (fun w ↦ pLagrangian f c α β w z lam mu) y
    let xNext := Optimization.metricProj X (y - η⁻¹ • g)
    ⟪g, xNext - y⟫_ℝ ≤ -(η / 2) * ‖xNext - y‖ ^ 2 := by
  intro g xNext
  have hmin := (isMinOn_approxPLagrangian_iff_metricProj ⟨y, hy⟩ hclosed hconv f c α β hη y z
    lam mu xNext).mpr rfl
  have hle : approxPLagrangian f c α β η y z lam mu xNext ≤
      approxPLagrangian f c α β η y z lam mu y := hmin.2 hy
  rw [approxPLagrangian_def, approxPLagrangian_self] at hle
  linarith

end ApproxLagrangian

/-! ### 2. Algorithm 1 State, Step, Iterates, and Step Properties -/

section AlgorithmDef

/-- State of Algorithm 1 at iteration `k`: primal variable `x`, perturbation `z`, multipliers
`lam` and `mu`, and summable step control `delta`. -/
@[ext]
structure PLagState (E F : Type*) where
  /-- Primal iterate `x_k`. -/
  x : E
  /-- Perturbation iterate `z_k`. -/
  z : F
  /-- Multiplier iterate `λ_k` for `c(x) = z`. -/
  lam : F
  /-- Auxiliary multiplier iterate `μ_k` for `z = 0`. -/
  mu : F
  /-- Geometric step control `δ_k`. -/
  delta : ℝ

variable {F : Type*} [NormedAddCommGroup F]

/-- Step size `γ_k = ρ * δ_k / (‖λ_k - μ_k‖ ^ 2 + 1)` in Algorithm 1. -/
noncomputable def gammaStep (α β : ℝ) (lam mu : F) (delta : ℝ) : ℝ :=
  (rhoParam α β * delta) / (‖lam - mu‖ ^ 2 + 1)

/-- Definitional unfolding of `gammaStep`. -/
theorem gammaStep_def (α β : ℝ) (lam mu : F) (delta : ℝ) :
    gammaStep α β lam mu delta = (rhoParam α β * delta) / (‖lam - mu‖ ^ 2 + 1) := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [InnerProductSpace ℝ F]

/-- Single iteration of Algorithm 1 (P-Lagrangian Alternating Direction Algorithm). -/
noncomputable def pLagStep (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s : PLagState E F) : PLagState E F :=
  let gx := gradient (fun y ↦ pLagrangian f c α β y s.z s.lam s.mu) s.x
  let xNext := Optimization.metricProj X (s.x - η⁻¹ • gx)
  let gam := gammaStep α β s.lam s.mu s.delta
  let muNext := s.mu + (gam / rhoParam α β) • (s.lam - s.mu)
  let lamNext := lambdaHat c α β xNext muNext
  let zNext := zHat α lamNext muNext
  let deltaNext := r * s.delta
  ⟨xNext, zNext, lamNext, muNext, deltaNext⟩

/-- Definitional unfolding of `pLagStep`. -/
theorem pLagStep_def (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s : PLagState E F) :
    pLagStep X f c α β η r s =
      let gx := gradient (fun y ↦ pLagrangian f c α β y s.z s.lam s.mu) s.x
      let xNext := Optimization.metricProj X (s.x - η⁻¹ • gx)
      let gam := gammaStep α β s.lam s.mu s.delta
      let muNext := s.mu + (gam / rhoParam α β) • (s.lam - s.mu)
      let lamNext := lambdaHat c α β xNext muNext
      let zNext := zHat α lamNext muNext
      ⟨xNext, zNext, lamNext, muNext, r * s.delta⟩ := rfl

/-- Primal coordinate `x` of `pLagStep`. -/
@[simp, grind =]
theorem pLagStep_x (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s : PLagState E F) :
    (pLagStep X f c α β η r s).x =
      Optimization.metricProj X
        (s.x - η⁻¹ • gradient (fun y ↦ pLagrangian f c α β y s.z s.lam s.mu) s.x) := rfl

/-- Auxiliary multiplier coordinate `μ` of `pLagStep`. -/
@[simp, grind =]
theorem pLagStep_mu (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s : PLagState E F) :
    (pLagStep X f c α β η r s).mu =
      s.mu + (gammaStep α β s.lam s.mu s.delta / rhoParam α β) • (s.lam - s.mu) := rfl

/-- Multiplier coordinate `λ` of `pLagStep`. -/
@[simp, grind =]
theorem pLagStep_lam (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s : PLagState E F) :
    (pLagStep X f c α β η r s).lam =
      lambdaHat c α β (pLagStep X f c α β η r s).x (pLagStep X f c α β η r s).mu := rfl

/-- Perturbation coordinate `z` of `pLagStep`. -/
@[simp, grind =]
theorem pLagStep_z (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s : PLagState E F) :
    (pLagStep X f c α β η r s).z =
      zHat α (pLagStep X f c α β η r s).lam (pLagStep X f c α β η r s).mu := rfl

/-- Step-control coordinate `δ` of `pLagStep`. -/
@[simp, grind =]
theorem pLagStep_delta (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s : PLagState E F) :
    (pLagStep X f c α β η r s).delta = r * s.delta := rfl

/-- Sequence of iterates `{ (x_k, z_k, λ_k, μ_k, δ_k) }_{k ∈ ℕ}` generated by Algorithm 1 from
initial state `s₀`. -/
noncomputable def pLagIter (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s₀ : PLagState E F) (k : ℕ) : PLagState E F :=
  Nat.rec s₀ (fun _ s ↦ pLagStep X f c α β η r s) k

/-- Initial state of `pLagIter`. -/
@[simp, grind =]
theorem pLagIter_zero (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s₀ : PLagState E F) :
    pLagIter X f c α β η r s₀ 0 = s₀ := rfl

/-- Recursive relation for `pLagIter`. -/
@[simp, grind =]
theorem pLagIter_succ (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s₀ : PLagState E F) (k : ℕ) :
    pLagIter X f c α β η r s₀ (k + 1) =
      pLagStep X f c α β η r (pLagIter X f c α β η r s₀ k) := rfl

/-- Closed form `δ_k = r ^ k * δ_0` for the step-control sequence. -/
theorem deltaIter_eq (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s₀ : PLagState E F) (k : ℕ) :
    (pLagIter X f c α β η r s₀ k).delta = r ^ k * s₀.delta := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pLagIter_succ, pLagStep_delta, ih, pow_succ']
    ring

/-- Positivity of `δ_k` when `0 < r` and `0 < δ_0`. -/
theorem deltaIter_pos (X : Set E) (f : E → ℝ) (c : E → F) (α β η : ℝ)
    {r : ℝ} (hr : 0 < r) {s₀ : PLagState E F} (hδ₀ : 0 < s₀.delta) (k : ℕ) :
    0 < (pLagIter X f c α β η r s₀ k).delta := by
  rw [deltaIter_eq]; positivity

/-- Upper bound `δ_k ≤ 1` when `0 ≤ r ≤ 1` and `δ_0 ≤ 1`. -/
theorem deltaIter_le_one (X : Set E) (f : E → ℝ) (c : E → F) (α β η : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {s₀ : PLagState E F} (hδ₀ : s₀.delta ≤ 1) (k : ℕ) :
    (pLagIter X f c α β η r s₀ k).delta ≤ 1 := by
  rw [deltaIter_eq]
  have hpow : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1
  nlinarith [pow_nonneg hr0 k]

/-- Primal update equation:
`(pLagIter ... (k + 1)).x = P_X[x_k - η⁻¹ ∇_x L_β(x_k, z_k, λ_k, μ_k)]`. -/
theorem xIter_succ_eq (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s₀ : PLagState E F) (k : ℕ) :
    let s := pLagIter X f c α β η r s₀ k
    (pLagIter X f c α β η r s₀ (k + 1)).x =
      Optimization.metricProj X
        (s.x - η⁻¹ • gradient (fun y ↦ pLagrangian f c α β y s.z s.lam s.mu) s.x) := rfl

/-- Auxiliary dual update equation `(pLagIter ... (k + 1)).mu = μ_k + (γ_k / ρ)(λ_k - μ_k)`. -/
theorem muIter_succ_eq (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s₀ : PLagState E F) (k : ℕ) :
    let s := pLagIter X f c α β η r s₀ k
    (pLagIter X f c α β η r s₀ (k + 1)).mu =
      s.mu + (gammaStep α β s.lam s.mu s.delta / rhoParam α β) • (s.lam - s.mu) := rfl

/-- For every `k ≥ 0`, `(pLagIter ... (k + 1)).x ∈ X` whenever `X` is nonempty, closed, convex. -/
theorem xIter_succ_mem {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (f : E → ℝ) (c : E → F) (α β η r : ℝ) (s₀ : PLagState E F) (k : ℕ) :
    (pLagIter X f c α β η r s₀ (k + 1)).x ∈ X := by
  rw [xIter_succ_eq]
  exact Optimization.metricProj_mem hne hclosed hconv _

/-- For every `k ≥ 0`, `(pLagIter ... (k + 1)).lam = lambdaHat c α β x_{k+1} μ_{k+1}`. -/
theorem lamIter_succ_eq_lambdaHat (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s₀ : PLagState E F) (k : ℕ) :
    (pLagIter X f c α β η r s₀ (k + 1)).lam =
      lambdaHat c α β (pLagIter X f c α β η r s₀ (k + 1)).x
        (pLagIter X f c α β η r s₀ (k + 1)).mu := rfl

/-- For every `k ≥ 0`, `(pLagIter ... (k + 1)).z = zHat α λ_{k+1} μ_{k+1}`. -/
theorem zIter_succ_eq_zHat (X : Set E) (f : E → ℝ) (c : E → F) (α β η r : ℝ)
    (s₀ : PLagState E F) (k : ℕ) :
    (pLagIter X f c α β η r s₀ (k + 1)).z =
      zHat α (pLagIter X f c α β η r s₀ (k + 1)).lam
        (pLagIter X f c α β η r s₀ (k + 1)).mu := rfl

/-- Exact `λ`-maximization property of `λ_{k+1}` over `Set.univ` when `0 < α` and `0 ≤ β`. -/
theorem lamIter_succ_isMaxOn (X : Set E) (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (η r : ℝ) (s₀ : PLagState E F) (k : ℕ) :
    IsMaxOn (fun lam ↦ reducedPLagrangian f c α β (pLagIter X f c α β η r s₀ (k + 1)).x lam
      (pLagIter X f c α β η r s₀ (k + 1)).mu) Set.univ
      (pLagIter X f c α β η r s₀ (k + 1)).lam :=
  isMaxOn_reducedPLagrangian_lam f c hα hβ _ _

/-- Exact `z`-minimization property of `z_{k+1}` over `Set.univ` when `0 < α`. -/
theorem zIter_succ_isMinOn (X : Set E) (f : E → ℝ) (c : E → F) {α : ℝ} (hα : 0 < α)
    (β η r : ℝ) (s₀ : PLagState E F) (k : ℕ) :
    IsMinOn (fun z ↦ pLagrangian f c α β (pLagIter X f c α β η r s₀ (k + 1)).x z
      (pLagIter X f c α β η r s₀ (k + 1)).lam (pLagIter X f c α β η r s₀ (k + 1)).mu)
      Set.univ (pLagIter X f c α β η r s₀ (k + 1)).z :=
  isMinOn_pLagrangian_z f c hα β _ _ _

/-- Whenever `z_k = ẑ(λ_k, μ_k)` (automatic for `k ≥ 1`), the `μ`-update equals the gradient
ascent step `μ_{k+1} = μ_k + γ_k • ∇_μ L_β(x_{k+1}, z_k, λ_k, μ_k)`. -/
theorem muIter_succ_eq_grad_mu [CompleteSpace F] (X : Set E) (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (η r : ℝ) (s₀ : PLagState E F) (k : ℕ)
    (hz : (pLagIter X f c α β η r s₀ k).z =
      zHat α (pLagIter X f c α β η r s₀ k).lam (pLagIter X f c α β η r s₀ k).mu) :
    let s := pLagIter X f c α β η r s₀ k
    let xNext := (pLagIter X f c α β η r s₀ (k + 1)).x
    let gam := gammaStep α β s.lam s.mu s.delta
    (pLagIter X f c α β η r s₀ (k + 1)).mu =
      s.mu + gam • gradient (fun nu ↦ pLagrangian f c α β xNext s.z s.lam nu) s.mu := by
  intro s xNext gam
  have hrho_pos := rhoParam_pos hα hβ
  have hgrad : gradient (fun nu ↦ pLagrangian f c α β xNext s.z s.lam nu) s.mu =
      (rhoParam α β)⁻¹ • (s.lam - s.mu) := by
    rw [hz]
    exact gradient_pLagrangian_mu_at_zHat f c hα hβ xNext s.lam s.mu
  rw [muIter_succ_eq, hgrad, smul_smul, ← div_eq_mul_inv]

end AlgorithmDef

/-! ### 3. Boundedness of the Auxiliary Multiplier Sequence `{μ_k}` (Lemma 1) -/

section BoundedMu

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- One-step difference bound for `μ_k`:
`‖μ_{k+1} - μ_k‖ ≤ δ_k / 2` whenever `0 < α`, `0 ≤ β`, `0 ≤ r`, and `0 ≤ δ_0`. -/
theorem norm_muIter_succ_sub_le (X : Set E) (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (η : ℝ) {r : ℝ} (hr : 0 ≤ r) {s₀ : PLagState E F}
    (hδ₀ : 0 ≤ s₀.delta) (k : ℕ) :
    ‖(pLagIter X f c α β η r s₀ (k + 1)).mu - (pLagIter X f c α β η r s₀ k).mu‖ ≤
      (pLagIter X f c α β η r s₀ k).delta / 2 := by
  set s := pLagIter X f c α β η r s₀ k
  have hrho_ne : rhoParam α β ≠ 0 := (rhoParam_pos hα hβ).ne'
  have hδk : 0 ≤ s.delta := by
    change 0 ≤ (pLagIter X f c α β η r s₀ k).delta
    rw [deltaIter_eq]; exact mul_nonneg (pow_nonneg hr k) hδ₀
  have hdiff : (pLagIter X f c α β η r s₀ (k + 1)).mu - s.mu =
      (s.delta / (‖s.lam - s.mu‖ ^ 2 + 1)) • (s.lam - s.mu) := by
    rw [muIter_succ_eq, add_sub_cancel_left, gammaStep_def]
    congr 1
    field_simp [hrho_ne]
    ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg hδk (by positivity))]
  have hhalf : ‖s.lam - s.mu‖ / (‖s.lam - s.mu‖ ^ 2 + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [sq_nonneg (‖s.lam - s.mu‖ - 1)]
  calc
    s.delta / (‖s.lam - s.mu‖ ^ 2 + 1) * ‖s.lam - s.mu‖
        = s.delta * (‖s.lam - s.mu‖ / (‖s.lam - s.mu‖ ^ 2 + 1)) := by ring
    _ ≤ s.delta * (1 / 2) := mul_le_mul_of_nonneg_left hhalf hδk
    _ = s.delta / 2 := by ring

/-- Partial-sum bound for `μ_k - μ_0`:
`‖μ_k - μ_0‖ ≤ (δ_0 / 2) * (∑ j ∈ Finset.range k, r ^ j)`. -/
theorem norm_muIter_sub_init_le_sum (X : Set E) (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (η : ℝ) {r : ℝ} (hr : 0 ≤ r) {s₀ : PLagState E F}
    (hδ₀ : 0 ≤ s₀.delta) (k : ℕ) :
    ‖(pLagIter X f c α β η r s₀ k).mu - s₀.mu‖ ≤
      (s₀.delta / 2) * ∑ j ∈ Finset.range k, r ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htri : ‖(pLagIter X f c α β η r s₀ (k + 1)).mu - s₀.mu‖ ≤
        ‖(pLagIter X f c α β η r s₀ (k + 1)).mu - (pLagIter X f c α β η r s₀ k).mu‖ +
          ‖(pLagIter X f c α β η r s₀ k).mu - s₀.mu‖ := by
      simpa [sub_eq_add_neg, add_assoc] using
        norm_add_le ((pLagIter X f c α β η r s₀ (k + 1)).mu - (pLagIter X f c α β η r s₀ k).mu)
          ((pLagIter X f c α β η r s₀ k).mu - s₀.mu)
    have hstep := norm_muIter_succ_sub_le X f c hα hβ η hr hδ₀ k
    rw [deltaIter_eq] at hstep
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- Uniform bound on `‖μ_k - μ_0‖` for `0 < α`, `0 ≤ β`, `0 ≤ r < 1`, and `0 ≤ δ_0`:
`‖μ_k - μ_0‖ ≤ δ_0 / (2 * (1 - r))`. -/
theorem norm_muIter_sub_init_le (X : Set E) (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (η : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) (k : ℕ) :
    ‖(pLagIter X f c α β η r s₀ k).mu - s₀.mu‖ ≤ s₀.delta / (2 * (1 - r)) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hsum_le : ∑ j ∈ Finset.range k, r ^ j ≤ (1 - r)⁻¹ := by
    have hgeom : (∑ j ∈ Finset.range k, r ^ j) * (1 - r) = 1 - r ^ k := geom_sum_mul_neg r k
    rw [← one_div, le_div_iff₀ h1mr, hgeom]
    linarith [pow_nonneg hr0 k]
  calc
    ‖(pLagIter X f c α β η r s₀ k).mu - s₀.mu‖
        ≤ (s₀.delta / 2) * ∑ j ∈ Finset.range k, r ^ j :=
      norm_muIter_sub_init_le_sum X f c hα hβ η hr0 hδ₀ k
    _ ≤ (s₀.delta / 2) * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = s₀.delta / (2 * (1 - r)) := by field_simp [h1mr.ne']

/-- Explicit uniform norm bound on `μ_k`: `‖μ_k‖ ≤ ‖μ_0‖ + δ_0 / (2 * (1 - r))`. -/
theorem norm_muIter_le (X : Set E) (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (η : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) (k : ℕ) :
    ‖(pLagIter X f c α β η r s₀ k).mu‖ ≤ ‖s₀.mu‖ + s₀.delta / (2 * (1 - r)) := by
  have h := norm_muIter_sub_init_le X f c hα hβ η hr0 hr1 hδ₀ k
  have hnorm : ‖(pLagIter X f c α β η r s₀ k).mu‖ ≤
      ‖s₀.mu‖ + ‖(pLagIter X f c α β η r s₀ k).mu - s₀.mu‖ := by
    simpa [sub_add_cancel] using
      norm_add_le s₀.mu ((pLagIter X f c α β η r s₀ k).mu - s₀.mu)
  linarith

/-- Boundedness of the auxiliary multiplier sequence `{μ_k}_{k ∈ ℕ}` generated by `pLagIter`
when `0 < α`, `0 ≤ β`, `0 ≤ r < 1`, and `0 ≤ δ_0`. -/
theorem isBounded_range_muIter (X : Set E) (f : E → ℝ) (c : E → F) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (η : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {s₀ : PLagState E F} (hδ₀ : 0 ≤ s₀.delta) :
    Bornology.IsBounded (Set.range fun k ↦ (pLagIter X f c α β η r s₀ k).mu) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : F)]
  refine ⟨‖s₀.mu‖ + s₀.delta / (2 * (1 - r)), ?_⟩
  rintro _ ⟨k, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using
    norm_muIter_le X f c hα hβ η hr0 hr1 hδ₀ k

end BoundedMu

end Papers.arxiv_2305_05009
