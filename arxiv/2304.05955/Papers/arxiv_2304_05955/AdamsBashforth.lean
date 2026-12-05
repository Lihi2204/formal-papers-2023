module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Tzounas, Gabriela Hug, "Unified
   Numerical Stability and Accuracy Analysis of the Partitioned-Solution Approach",
   arXiv:2304.05955, https://arxiv.org/abs/2304.05955. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.FiniteDifference
public import Papers.arxiv_2304_05955.DelayAndValidation

/-!
# Generic Adams-Bashforth Predictor-Corrector Methods and Companion Pencils

This module formalizes Section IV-D (`Generic Adams-Bashforth PC Methods`) and Appendix B
(`sec:proof:diff`) of Tzounas and Hug, *Unified Numerical Stability and Accuracy Analysis of the
Partitioned-Solution Approach* (`arXiv:2304.05955`).

## Main declarations

- `adamsExpandedCoeff` and `adamsPredictorSum_eq_expanded`: re-indexing $\sum_{j=0}^{d} \gamma_j
  (\mathrm{Polynomial.backwardDiff}\;1)^j u_n = \sum_{\mathrm{idx}=0}^{d} c_{\mathrm{idx}}
  u_{n - d + \mathrm{idx}}$ (`eq:adams:pred:2`) using canonical `PaperLib` backward finite
  differences.
- `adamsBashforthPredictor`, `adamsBashforthPredictor_eq_expanded`,
  `adamsBashforthCorrectorStep`, `adamsBashforthIter`, `adamsBashforthIter_eq_of_isDAEEquilibrium`,
  and `adamsBashforthIter_oneStep_eq_heun`: the nonlinear $(d + 1)$-step Adams-Bashforth
  predictor-corrector method (`eq:adams`), its expanded history form (`eq:adams:pred:2`), its
  steady-state equilibrium fixed-point property (`psastab.tex:1625`), and its $k = 1$
  specialization to Heun's method (`eq:mem`).
- `linAdamsPredictor`, `linAdamsCorrectorStep`, `linAdamsIterate`, `linAdamsIterate_expanded_eq`,
  `linAdamsIterate_succ_eq`, `adamsStateMatrixR`, `adamsAlgMatrixQ`, `adamsHistoryBlockH`,
  `adamsExtrapLeadMatrixK`, and `adamsPerfectLeadMatrixK`: unrolling of $r + 1$ linearized
  Adams-Bashforth corrector iterations into explicit $(d + 1)$-step DAE block matrices $R_j, Q_j,
  H_j$ (`eq:adams:xt:lin:2`, `eq:adams:lin:aug`).
- `companionPencilE`, `companionPencilA`, `companionPencil_step_iff`, `companionPencil_eig_iff`,
  `linAdamsBlockStep_extrap_iff`, `linAdamsBlockStep_perfect_iff`,
  `companionPencil_extrap_oneStep_eq_heun`, and `companionPencil_perfect_oneStep_eq_heun`:
  first-order companion-pencil linearization $\mathcal{E} \mathbf{y}_{n+1} = \mathcal{A}
  \mathbf{y}_n$ (`eq:difference`) for arbitrary order $k = d + 1 \ge 1$, direct equivalence
  from the linearized DAE step under both extrapolation and perfect interfacing, and exact
  $k = 1$ reduction to `HeunPC`.

## Source correspondence

- `psastab.tex`, Section IV-D (`eq:adams`, `eq:difference`)
- `psastab.tex`, Appendix B (`sec:proof:diff`, `eq:adams:pred:2`--`eq:adams:lin:aug`)

## Formalization Notes

See `README.md#formalization-notes` concerning the lead matrix $K$ in `eq:adams:lin:aug`
under perfect interfacing (`psastab.tex:1044, 1697`).
-/

public section

namespace Papers.arxiv_2304_05955

open Matrix

-- ### Backward Difference Re-Indexing and Adams-Bashforth Predictor Expansion

private lemma backwardDiff_eq_sum_module {R X : Type*}
    [Ring R] [AddCommGroup X] [Module R X]
    (u : ℤ → X) (j : ℕ) (n : ℤ) :
    (_root_.backwardDiff (1 : ℤ))^[j] u n =
      ∑ m ∈ Finset.range (j + 1), ((-1 : R) ^ m * (Nat.choose j m : R)) • u (n - (m : ℤ)) := by
  rw [_root_.backwardDiff_iter_eq_sum_range (1 : ℤ) u j n]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hz : ((-1 : ℤ) ^ m * (Nat.choose j m : ℤ)) • u (n - m • (1 : ℤ)) =
      (((-1 : ℤ) ^ m * (Nat.choose j m : ℤ) : ℤ) • u (n - (m : ℤ))) := by
    simp
  rw [hz, ← Int.cast_smul_eq_zsmul R]
  congr 1
  push_cast
  rfl

/-- Expanded history coefficient $c_{\mathrm{idx}} = \sum_{j = d - \mathrm{idx}}^{d}
(-1)^{d - \mathrm{idx}} \binom{j}{d - \mathrm{idx}} \gamma_j$ converting backward differences
$\sum_{j=0}^{d} \gamma_j (\mathrm{backwardDiff}\;1)^j u_n$ to values at $u_{n - d + \mathrm{idx}}$
(`eq:adams:pred:2`, with $k = d + 1$). -/
@[expose] def adamsExpandedCoeff {R : Type*} [CommRing R] {d : ℕ}
    (gamma : Fin (d + 1) → R) (idx : Fin (d + 1)) : R :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ d - (idx : ℕ) ≤ (j : ℕ)),
    ((-1 : R) ^ (d - (idx : ℕ)) * (Nat.choose (j : ℕ) (d - (idx : ℕ)) : R)) * gamma j

/-- Unfolding equation for `adamsExpandedCoeff`. -/
lemma adamsExpandedCoeff_def {R : Type*} [CommRing R] {d : ℕ}
    (gamma : Fin (d + 1) → R) (idx : Fin (d + 1)) :
    adamsExpandedCoeff gamma idx =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ d - (idx : ℕ) ≤ (j : ℕ)),
        ((-1 : R) ^ (d - (idx : ℕ)) * (Nat.choose (j : ℕ) (d - (idx : ℕ)) : R)) * gamma j := rfl

/-- Re-indexing identity (`eq:adams:pred:2`, Appendix B):
$$\sum_{j=0}^{d} \gamma_j \nabla^j u_n = \sum_{\mathrm{idx}=0}^{d} c_{\mathrm{idx}}
  u_{n - d + \mathrm{idx}}.$$ -/
theorem adamsPredictorSum_eq_expanded {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    {d : ℕ} (gamma : Fin (d + 1) → R) (u : ℤ → X) (n : ℤ) :
    ∑ j : Fin (d + 1), gamma j • (_root_.backwardDiff (1 : ℤ))^[(j : ℕ)] u n =
      ∑ idx : Fin (d + 1), adamsExpandedCoeff gamma idx • u (n - (d : ℤ) + (idx : ℤ)) := by
  simp_rw [backwardDiff_eq_sum_module (R := R) u _ n, Finset.smul_sum, smul_smul,
    adamsExpandedCoeff_def, Finset.sum_smul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p (hp : p ∈ Finset.univ.sigma fun j : Fin (d + 1) ↦ Finset.range ((j : ℕ) + 1)) ↦
      (⟨⟨d - p.2, by omega⟩, p.1⟩ : (_ : Fin (d + 1)) × Fin (d + 1)))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hp₁ hp₂
    have hj : p₁.1 = p₂.1 := congrArg Sigma.snd heq
    have hm_sub : d - p₁.2 = d - p₂.2 := congrArg (fun q ↦ (q.1 : ℕ)) heq
    have hp₁le : p₁.2 ≤ d := by omega
    have hp₂le : p₂.2 ≤ d := by omega
    have hm : p₁.2 = p₂.2 := by omega
    exact Sigma.ext hj (heq_of_eq hm)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
    refine ⟨⟨q.2, d - (q.1 : ℕ)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and]
      omega
    · apply Sigma.ext
      · ext
        dsimp
        omega
      · rfl
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hp
    have hd_sub : d - (d - p.2) = p.2 := by omega
    have hidx : n - (p.2 : ℤ) = n - (d : ℤ) + ((d - p.2 : ℕ) : ℤ) := by
      have hle : p.2 ≤ d := by omega
      have hcast : ((d - p.2 : ℕ) : ℤ) = (d : ℤ) - (p.2 : ℤ) := Int.ofNat_sub hle
      linarith
    dsimp only
    rw [hd_sub, hidx, mul_comm (gamma p.1)]

-- ### Nonlinear k-Step Adams-Bashforth Predictor-Corrector and Fixed Point

/-- Explicit $(d + 1)$-step Adams-Bashforth predictor (`eq:adams`):
$\xi^{(0)}_{n+1} = x_n + h \sum_{j=0}^{d} \gamma_j \nabla^j f(x_n, y_n)$. -/
@[expose] def adamsBashforthPredictor {R X Y : Type*}
    [CommRing R] [AddCommGroup X] [Module R X] {d : ℕ}
    (gamma : Fin (d + 1) → R) (f : X → Y → X) (h : R)
    (xHist : ℤ → X) (yHist : ℤ → Y) (n : ℤ) : X :=
  xHist n + h • ∑ j : Fin (d + 1),
    gamma j • (_root_.backwardDiff (1 : ℤ))^[(j : ℕ)] (fun m ↦ f (xHist m) (yHist m)) n

/-- Unfolding equation for `adamsBashforthPredictor`. -/
lemma adamsBashforthPredictor_def {R X Y : Type*}
    [CommRing R] [AddCommGroup X] [Module R X] {d : ℕ}
    (gamma : Fin (d + 1) → R) (f : X → Y → X) (h : R)
    (xHist : ℤ → X) (yHist : ℤ → Y) (n : ℤ) :
    adamsBashforthPredictor gamma f h xHist yHist n =
      xHist n + h • ∑ j : Fin (d + 1),
        gamma j • (_root_.backwardDiff (1 : ℤ))^[(j : ℕ)] (fun m ↦ f (xHist m) (yHist m)) n :=
  rfl

/-- Expanded history-value form (`eq:adams:pred:2`, Appendix B) of `adamsBashforthPredictor`:
$\xi^{(0)}_{n+1} = x_n + h \sum_{\mathrm{idx}=0}^{d} c_{\mathrm{idx}}
f(x_{n-d+\mathrm{idx}}, y_{n-d+\mathrm{idx}})$. -/
theorem adamsBashforthPredictor_eq_expanded {R X Y : Type*}
    [CommRing R] [AddCommGroup X] [Module R X] {d : ℕ}
    (gamma : Fin (d + 1) → R) (f : X → Y → X) (h : R)
    (xHist : ℤ → X) (yHist : ℤ → Y) (n : ℤ) :
    adamsBashforthPredictor gamma f h xHist yHist n =
      xHist n + h • ∑ idx : Fin (d + 1),
        adamsExpandedCoeff gamma idx •
          f (xHist (n - (d : ℤ) + (idx : ℤ))) (yHist (n - (d : ℤ) + (idx : ℤ))) := by
  rw [adamsBashforthPredictor_def, adamsPredictorSum_eq_expanded]

/-- Single corrector step (`eq:adams`) of a $(d + 1)$-step Adams-Bashforth scheme:
$\xi^{(i)}_{n+1} = x_n + h b_{d+1} f(\xi^{(i-1)}_{n+1}, y_{\mathrm{int}}) +
h \sum_{j=0}^{d} b_j f(x_{n-d+j}, y_{n-d+j})$. -/
@[expose] def adamsBashforthCorrectorStep {R X Y : Type*}
    [CommRing R] [AddCommGroup X] [Module R X] {d : ℕ}
    (b : Fin (d + 1) → R) (bLead : R) (f : X → Y → X) (h : R)
    (xHist : ℤ → X) (yHist : ℤ → Y) (n : ℤ) (yInt : Y) (xiPrev : X) : X :=
  xHist n + (h * bLead) • f xiPrev yInt +
    h • ∑ j : Fin (d + 1),
      b j • f (xHist (n - (d : ℤ) + (j : ℤ))) (yHist (n - (d : ℤ) + (j : ℤ)))

/-- Unfolding equation for `adamsBashforthCorrectorStep`. -/
lemma adamsBashforthCorrectorStep_def {R X Y : Type*}
    [CommRing R] [AddCommGroup X] [Module R X] {d : ℕ}
    (b : Fin (d + 1) → R) (bLead : R) (f : X → Y → X) (h : R)
    (xHist : ℤ → X) (yHist : ℤ → Y) (n : ℤ) (yInt : Y) (xiPrev : X) :
    adamsBashforthCorrectorStep b bLead f h xHist yHist n yInt xiPrev =
      xHist n + (h * bLead) • f xiPrev yInt +
        h • ∑ j : Fin (d + 1),
          b j • f (xHist (n - (d : ℤ) + (j : ℤ))) (yHist (n - (d : ℤ) + (j : ℤ))) := rfl

/-- The $r$-th iterate $\xi^{(r)}_{n+1}$ of the $(d + 1)$-step Adams-Bashforth
predictor-corrector scheme. -/
@[expose] def adamsBashforthIter {R X Y : Type*}
    [CommRing R] [AddCommGroup X] [Module R X] {d : ℕ}
    (gamma b : Fin (d + 1) → R) (bLead : R) (f : X → Y → X) (h : R)
    (xHist : ℤ → X) (yHist : ℤ → Y) (n : ℤ) (yInt : Y) : ℕ → X
  | 0 => adamsBashforthPredictor gamma f h xHist yHist n
  | r + 1 =>
    adamsBashforthCorrectorStep b bLead f h xHist yHist n yInt
      (adamsBashforthIter gamma b bLead f h xHist yHist n yInt r)

/-- Base step $r = 0$ of `adamsBashforthIter`. -/
@[simp]
theorem adamsBashforthIter_zero {R X Y : Type*}
    [CommRing R] [AddCommGroup X] [Module R X] {d : ℕ}
    (gamma b : Fin (d + 1) → R) (bLead : R) (f : X → Y → X) (h : R)
    (xHist : ℤ → X) (yHist : ℤ → Y) (n : ℤ) (yInt : Y) :
    adamsBashforthIter gamma b bLead f h xHist yHist n yInt 0 =
      adamsBashforthPredictor gamma f h xHist yHist n := rfl

/-- Inductive step of `adamsBashforthIter`. -/
@[simp]
theorem adamsBashforthIter_succ {R X Y : Type*}
    [CommRing R] [AddCommGroup X] [Module R X] {d : ℕ}
    (gamma b : Fin (d + 1) → R) (bLead : R) (f : X → Y → X) (h : R)
    (xHist : ℤ → X) (yHist : ℤ → Y) (n : ℤ) (yInt : Y) (r : ℕ) :
    adamsBashforthIter gamma b bLead f h xHist yHist n yInt (r + 1) =
      adamsBashforthCorrectorStep b bLead f h xHist yHist n yInt
        (adamsBashforthIter gamma b bLead f h xHist yHist n yInt r) := rfl

/-- Equilibrium fixed-point property (`psastab.tex:1625`, Appendix B): if $(x_0, y_0)$ is a DAE
equilibrium (`IsDAEEquilibrium f g x₀ y₀`) and the system has remained at $(x_0, y_0)$ for the
preceding $d + 1$ steps, then $(x_0, y_0)$ is a fixed point of the $(d + 1)$-step Adams-Bashforth
predictor-corrector scheme for every $r \in \mathbb{N}$ when $y_{\mathrm{int}} = y_0$. -/
theorem adamsBashforthIter_eq_of_isDAEEquilibrium {R X Y : Type*}
    [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] {d : ℕ}
    (gamma b : Fin (d + 1) → R) (bLead : R) {f : X → Y → X} {g : X → Y → Y}
    {x₀ : X} {y₀ : Y} (heq : IsDAEEquilibrium f g x₀ y₀) (h : R)
    (xHist : ℤ → X) (yHist : ℤ → Y) (n : ℤ)
    (hx_steady : ∀ m : ℕ, m ≤ d → xHist (n - (m : ℤ)) = x₀)
    (hy_steady : ∀ m : ℕ, m ≤ d → yHist (n - (m : ℤ)) = y₀) (r : ℕ) :
    adamsBashforthIter gamma b bLead f h xHist yHist n y₀ r = x₀ ∧ h • g x₀ y₀ = 0 := by
  refine ⟨?_, by simp [heq.2]⟩
  have hx_win : ∀ idx : Fin (d + 1), xHist (n - (d : ℤ) + (idx : ℤ)) = x₀ := by
    intro idx
    have hidx_eq : n - (d : ℤ) + (idx : ℤ) = n - ((d - (idx : ℕ) : ℕ) : ℤ) := by
      have hcast : ((d - (idx : ℕ) : ℕ) : ℤ) = (d : ℤ) - (idx : ℤ) :=
        Int.ofNat_sub (Nat.le_of_lt_succ idx.isLt)
      linarith
    rw [hidx_eq]
    exact hx_steady (d - (idx : ℕ)) (Nat.sub_le d (idx : ℕ))
  have hy_win : ∀ idx : Fin (d + 1), yHist (n - (d : ℤ) + (idx : ℤ)) = y₀ := by
    intro idx
    have hidx_eq : n - (d : ℤ) + (idx : ℤ) = n - ((d - (idx : ℕ) : ℕ) : ℤ) := by
      have hcast : ((d - (idx : ℕ) : ℕ) : ℤ) = (d : ℤ) - (idx : ℤ) :=
        Int.ofNat_sub (Nat.le_of_lt_succ idx.isLt)
      linarith
    rw [hidx_eq]
    exact hy_steady (d - (idx : ℕ)) (Nat.sub_le d (idx : ℕ))
  have hxn : xHist n = x₀ := by simpa using hx_steady 0 (Nat.zero_le d)
  induction r with
  | zero =>
    rw [adamsBashforthIter_zero, adamsBashforthPredictor_eq_expanded, hxn]
    simp [hx_win, hy_win, heq.1]
  | succ r ih =>
    rw [adamsBashforthIter_succ, adamsBashforthCorrectorStep_def, ih, hxn]
    simp [hx_win, hy_win, heq.1]

/-- Specialization of the generic Adams-Bashforth predictor-corrector method (`eq:adams`) to
$k = 1$ ($d = 0$), $\gamma_0 = 1$, and $b_0 = b_1 = 1/2$, recovering Heun's method (`eq:mem`) for
every number of corrector steps $r \in \mathbb{N}$ (`psastab.tex:1041`). -/
theorem adamsBashforthIter_oneStep_eq_heun {R X Y : Type*}
    [Field R] [AddCommGroup X] [Module R X]
    (f : X → Y → X) (h : R) (xHist : ℤ → X) (yHist : ℤ → Y) (n : ℤ) (yInt : Y) (r : ℕ) :
    adamsBashforthIter (d := 0) (fun _ ↦ (1 : R)) (fun _ ↦ (1 / 2 : R)) (1 / 2 : R)
      f h xHist yHist n yInt r =
      heunCorrectorIter f h (xHist n) (yHist n) yInt r := by
  have hhalf : h * (1 / 2 : R) = h / 2 := by ring
  induction r with
  | zero =>
    rw [adamsBashforthIter_zero, adamsBashforthPredictor_eq_expanded]
    simp [heunCorrectorIter_zero, heunPredictor_def, adamsExpandedCoeff_def]
  | succ r ih =>
    simp only [adamsBashforthIter_succ, adamsBashforthCorrectorStep_def, heunCorrectorIter_succ, ih,
      Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Fin.val_zero, CharP.cast_eq_zero,
      sub_zero, add_zero, smul_smul, hhalf]
    rw [add_right_comm]

-- ### Linearized Adams-Bashforth Unrolling (Appendix B, eq:adams:xt:lin:2, eq:adams:lin:aug)

/-- Linearized $(d + 1)$-step Adams-Bashforth predictor (`eq:adams:pred:lin`) expressed in expanded
coefficients $c_0, \dots, c_d$. -/
@[expose] def linAdamsPredictor {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] {d : ℕ}
    (c : Fin (d + 1) → R) (h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dxHist : Fin (d + 1) → (m → R)) (dyHist : Fin (d + 1) → (n → R)) : m → R :=
  dxHist (Fin.last d) +
    h • ∑ j : Fin (d + 1), c j • (fx *ᵥ dxHist j + fy *ᵥ dyHist j)

/-- Unfolding equation for `linAdamsPredictor`. -/
lemma linAdamsPredictor_def {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] {d : ℕ}
    (c : Fin (d + 1) → R) (h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dxHist : Fin (d + 1) → (m → R)) (dyHist : Fin (d + 1) → (n → R)) :
    linAdamsPredictor c h fx fy dxHist dyHist =
      dxHist (Fin.last d) +
        h • ∑ j : Fin (d + 1), c j • (fx *ᵥ dxHist j + fy *ᵥ dyHist j) := rfl

/-- Linearized $(d + 1)$-step Adams-Bashforth corrector step (`eq:adams:corr:lin`). -/
@[expose] def linAdamsCorrectorStep {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] {d : ℕ}
    (b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dxHist : Fin (d + 1) → (m → R)) (dyHist : Fin (d + 1) → (n → R))
    (dyInt : n → R) (xiPrev : m → R) : m → R :=
  dxHist (Fin.last d) +
    h • ∑ j : Fin (d + 1), b j • (fx *ᵥ dxHist j + fy *ᵥ dyHist j) +
    (h * bLead) • (fx *ᵥ xiPrev + fy *ᵥ dyInt)

/-- Unfolding equation for `linAdamsCorrectorStep`. -/
lemma linAdamsCorrectorStep_def {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] {d : ℕ}
    (b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dxHist : Fin (d + 1) → (m → R)) (dyHist : Fin (d + 1) → (n → R))
    (dyInt : n → R) (xiPrev : m → R) :
    linAdamsCorrectorStep b bLead h fx fy dxHist dyHist dyInt xiPrev =
      dxHist (Fin.last d) +
        h • ∑ j : Fin (d + 1), b j • (fx *ᵥ dxHist j + fy *ᵥ dyHist j) +
        (h * bLead) • (fx *ᵥ xiPrev + fy *ᵥ dyInt) := rfl

/-- Recursive $r$-th linearized Adams-Bashforth state iterate $\tilde{\xi}^{(r)}_{n+1}$. -/
@[expose] def linAdamsIterate {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dxHist : Fin (d + 1) → (m → R)) (dyHist : Fin (d + 1) → (n → R)) (dyInt : n → R) :
    ℕ → (m → R)
  | 0 => linAdamsPredictor c h fx fy dxHist dyHist
  | r + 1 =>
    linAdamsCorrectorStep b bLead h fx fy dxHist dyHist dyInt
      (linAdamsIterate c b bLead h fx fy dxHist dyHist dyInt r)

/-- Base step $r = 0$ of `linAdamsIterate`. -/
@[simp]
theorem linAdamsIterate_zero {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dxHist : Fin (d + 1) → (m → R)) (dyHist : Fin (d + 1) → (n → R)) (dyInt : n → R) :
    linAdamsIterate c b bLead h fx fy dxHist dyHist dyInt 0 =
      linAdamsPredictor c h fx fy dxHist dyHist := rfl

/-- Inductive step of `linAdamsIterate`. -/
@[simp]
theorem linAdamsIterate_succ {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dxHist : Fin (d + 1) → (m → R)) (dyHist : Fin (d + 1) → (n → R)) (dyInt : n → R)
    (r : ℕ) :
    linAdamsIterate c b bLead h fx fy dxHist dyHist dyInt (r + 1) =
      linAdamsCorrectorStep b bLead h fx fy dxHist dyHist dyInt
        (linAdamsIterate c b bLead h fx fy dxHist dyHist dyInt r) := rfl

/-- Bridge showing that defining `linAdamsPredictor` via `adamsExpandedCoeff gamma` matches the
linearized backward-difference predictor sum (`eq:adams:pred:lin`, `eq:adams:pred:2`). -/
theorem linAdamsPredictor_expanded_eq {m n R : Type*}
    [Fintype m] [Fintype n] [CommRing R] {d : ℕ}
    (gamma : Fin (d + 1) → R) (h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dxHist : ℤ → (m → R)) (dyHist : ℤ → (n → R)) (zIdx : ℤ) :
    linAdamsPredictor (adamsExpandedCoeff gamma) h fx fy
        (fun idx ↦ dxHist (zIdx - (d : ℤ) + (idx : ℤ)))
        (fun idx ↦ dyHist (zIdx - (d : ℤ) + (idx : ℤ))) =
      dxHist zIdx + h • ∑ j : Fin (d + 1),
        gamma j • (_root_.backwardDiff (1 : ℤ))^[(j : ℕ)]
          (fun p ↦ fx *ᵥ dxHist p + fy *ᵥ dyHist p) zIdx := by
  have hlast : dxHist (zIdx - (d : ℤ) + ((Fin.last d : Fin (d + 1)) : ℤ)) = dxHist zIdx := by
    simp
  rw [linAdamsPredictor_def, hlast,
    adamsPredictorSum_eq_expanded gamma (fun p ↦ fx *ᵥ dxHist p + fy *ᵥ dyHist p) zIdx]

/-- Unrolling $r + 1$ linearized Adams-Bashforth corrector iterations (`eq:adams:xt:lin:2`,
Appendix B) into an explicit linear combination of the $d + 1$ history steps and
$\tilde{y}_{\mathrm{int}}$ via the matrix polynomial $P_r = \sum_{m=0}^r (h b_{d+1} f_x)^m$ and
$A_{r+1} = (h b_{d+1} f_x)^{r+1}$. -/
theorem linAdamsIterate_succ_eq {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dxHist : Fin (d + 1) → (m → R)) (dyHist : Fin (d + 1) → (n → R)) (dyInt : n → R) (r : ℕ) :
    linAdamsIterate c b bLead h fx fy dxHist dyHist dyInt (r + 1) =
      (heunPolyMatrix (h * bLead) fx r + ((h * bLead) • fx) ^ (r + 1)) *ᵥ dxHist (Fin.last d) +
        h • ∑ j : Fin (d + 1),
          ((b j • heunPolyMatrix (h * bLead) fx r + c j • ((h * bLead) • fx) ^ (r + 1)) *ᵥ
            (fx *ᵥ dxHist j + fy *ᵥ dyHist j)) +
        (h * bLead) • (heunPolyMatrix (h * bLead) fx r *ᵥ (fy *ᵥ dyInt)) := by
  have hstep_poly : ∀ (k : ℕ) (u : m → R),
      (h * bLead) • (fx *ᵥ (heunPolyMatrix (h * bLead) fx k *ᵥ u)) =
        ((h * bLead) • (fx * heunPolyMatrix (h * bLead) fx k)) *ᵥ u := by
    intro k u
    rw [Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  have hstep_pow : ∀ (k : ℕ) (u : m → R),
      (h * bLead) • (fx *ᵥ (((h * bLead) • fx) ^ (k + 1) *ᵥ u)) =
        (((h * bLead) • fx) ^ (k + 2)) *ᵥ u := by
    intro k u
    rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← Matrix.smul_mul,
      ← pow_succ' ((h * bLead) • fx) (k + 1)]
  induction r with
  | zero =>
    simp only [linAdamsIterate_succ, linAdamsIterate_zero, linAdamsCorrectorStep_def,
      linAdamsPredictor_def, heunPolyMatrix_zero, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul,
      Finset.smul_sum, smul_smul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_add,
      Finset.mul_sum]
    have hsum :
        (∑ x : Fin (d + 1), (h * b x * (fx *ᵥ dxHist x) i + h * b x * (fy *ᵥ dyHist x) i)) +
          (∑ x : Fin (d + 1),
            (h * bLead * (h * c x * (fx *ᵥ (fx *ᵥ dxHist x)) i) +
              h * bLead * (h * c x * (fx *ᵥ (fy *ᵥ dyHist x)) i))) =
          ∑ x : Fin (d + 1),
            (h * (b x * (fx *ᵥ dxHist x) i) +
              h * (c x * (((h * bLead) • fx) ^ (0 + 1) *ᵥ (fx *ᵥ dxHist x)) i) +
              (h * (b x * (fy *ᵥ dyHist x) i) +
                h * (c x * (((h * bLead) • fx) ^ (0 + 1) *ᵥ (fy *ᵥ dyHist x)) i))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [zero_add, pow_one, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [zero_add, pow_one, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hsum ⊢
    linear_combination hsum
  | succ r ih =>
    simp only [linAdamsIterate_succ, linAdamsCorrectorStep_def] at ih ⊢
    rw [ih, heunPolyMatrix_succ_left (h * bLead) fx r]
    have hdist_fx :
        (h * bLead) •
            (fx *ᵥ
              ((heunPolyMatrix (h * bLead) fx r + ((h * bLead) • fx) ^ (r + 1)) *ᵥ
                  dxHist (Fin.last d) +
                h • ∑ j : Fin (d + 1),
                  ((b j • heunPolyMatrix (h * bLead) fx r +
                    c j • ((h * bLead) • fx) ^ (r + 1)) *ᵥ
                      (fx *ᵥ dxHist j + fy *ᵥ dyHist j)) +
                (h * bLead) • (heunPolyMatrix (h * bLead) fx r *ᵥ (fy *ᵥ dyInt)))) =
          ((h * bLead) • (fx * heunPolyMatrix (h * bLead) fx r) +
              ((h * bLead) • fx) ^ (r + 2)) *ᵥ dxHist (Fin.last d) +
            h • ∑ j : Fin (d + 1),
              ((b j • ((h * bLead) • (fx * heunPolyMatrix (h * bLead) fx r)) +
                c j • (((h * bLead) • fx) ^ (r + 2))) *ᵥ
                  (fx *ᵥ dxHist j + fy *ᵥ dyHist j)) +
            (h * bLead) •
              (((h * bLead) • (fx * heunPolyMatrix (h * bLead) fx r)) *ᵥ (fy *ᵥ dyInt)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add, smul_add, smul_add]
      congr 1
      · congr 1
        · rw [Matrix.add_mulVec, Matrix.mulVec_add, smul_add, hstep_poly, hstep_pow,
            Matrix.add_mulVec]
        · rw [Matrix.mulVec_smul, smul_comm (h * bLead) h, Matrix.mulVec_sum, Finset.smul_sum]
          refine congrArg (h • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [Matrix.add_mulVec, Matrix.mulVec_add, smul_add, Matrix.smul_mulVec,
            Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm (h * bLead) (b j),
            smul_comm (h * bLead) (c j), hstep_poly, hstep_pow, Matrix.add_mulVec,
            ← Matrix.smul_mulVec (b j), ← Matrix.smul_mulVec (c j)]
      · rw [Matrix.mulVec_smul, smul_comm (h * bLead), hstep_poly]
    rw [smul_add, hdist_fx]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Finset.smul_sum, smul_add]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    have hsum_eq :
        (∑ x : Fin (d + 1),
            (h * (b x * (fx *ᵥ dxHist x) i) + h * (b x * (fy *ᵥ dyHist x) i))) +
          (∑ x : Fin (d + 1),
            (h * (b x * ((h * bLead) * ((fx * heunPolyMatrix (h * bLead) fx r) *ᵥ
                (fx *ᵥ dxHist x + fy *ᵥ dyHist x)) i)) +
              h * (c x * (((h * bLead) • fx) ^ (r + 2) *ᵥ
                (fx *ᵥ dxHist x + fy *ᵥ dyHist x)) i))) =
          ∑ x : Fin (d + 1),
            (h * (b x * (fx *ᵥ dxHist x + fy *ᵥ dyHist x) i) +
              h * (b x * ((h * bLead) * ((fx * heunPolyMatrix (h * bLead) fx r) *ᵥ
                (fx *ᵥ dxHist x + fy *ᵥ dyHist x)) i)) +
              h * (c x * (((h * bLead) • fx) ^ (r + 1 + 1) *ᵥ
                (fx *ᵥ dxHist x + fy *ᵥ dyHist x)) i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.add_apply]
      ring
    linear_combination hsum_eq

/-- State coefficient matrix $R_j$ (`eq:adams:xt:lin:2`, indexed by lag $j \in \mathrm{Fin}(d+1)$
where $j = 0$ corresponds to time $n$ and $j = d$ corresponds to time $n - d$). Here `extraQ`
equals $I + h b_0 \dots$ at $j = 0$ and $(P_r + A_{r+1})$ is included on $j = 0$. -/
@[expose] def adamsStateMatrixR {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (r : ℕ)
    (j : Fin (d + 1)) : Matrix m m R :=
  (if j = 0 then heunPolyMatrix (h * bLead) fx r + ((h * bLead) • fx) ^ (r + 1) else 0) +
    h • ((b j.rev • heunPolyMatrix (h * bLead) fx r +
      c j.rev • ((h * bLead) • fx) ^ (r + 1)) * fx)

/-- Unfolding equation for `adamsStateMatrixR`. -/
lemma adamsStateMatrixR_def {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (r : ℕ) (j : Fin (d + 1)) :
    adamsStateMatrixR c b bLead h fx r j =
      (if j = 0 then heunPolyMatrix (h * bLead) fx r + ((h * bLead) • fx) ^ (r + 1) else 0) +
        h • ((b j.rev • heunPolyMatrix (h * bLead) fx r +
          c j.rev • ((h * bLead) • fx) ^ (r + 1)) * fx) := rfl

/-- Algebraic coefficient matrix $Q_j$ (`eq:adams:xt:lin:2`, lag $j \in \mathrm{Fin}(d+1)$) under
extrapolation ($\tilde{y}_{\mathrm{int}} = \tilde{y}_n$, where `extrapFlag = true` adds the
$h b_{\mathrm{lead}} P_r f_y$ interface contribution to $Q_0$) or perfect interfacing
(`extrapFlag = false`, where $Q_j$ contains only the history contribution and the lead term moves to
$K$). -/
@[expose] def adamsAlgMatrixQ {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (r : ℕ) (extrapFlag : Bool) (j : Fin (d + 1)) : Matrix m n R :=
  h • ((b j.rev • heunPolyMatrix (h * bLead) fx r +
      c j.rev • ((h * bLead) • fx) ^ (r + 1)) * fy) +
    (if extrapFlag && j = 0 then (h * bLead) • (heunPolyMatrix (h * bLead) fx r * fy) else 0)

/-- Unfolding equation for `adamsAlgMatrixQ`. -/
lemma adamsAlgMatrixQ_def {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (r : ℕ) (extrapFlag : Bool) (j : Fin (d + 1)) :
    adamsAlgMatrixQ c b bLead h fx fy r extrapFlag j =
      h • ((b j.rev • heunPolyMatrix (h * bLead) fx r +
          c j.rev • ((h * bLead) • fx) ^ (r + 1)) * fy) +
        (if extrapFlag && j = 0 then
          (h * bLead) • (heunPolyMatrix (h * bLead) fx r * fy) else 0) := rfl

/-- Block history matrix $H_j = \begin{bmatrix} R_j & Q_j \\ 0 & 0 \end{bmatrix}$
(`eq:adams:lin:aug`, Appendix B) for lag $j \in \mathrm{Fin}(d+1)$. -/
@[expose] def adamsHistoryBlockH {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (r : ℕ) (extrapFlag : Bool) (j : Fin (d + 1)) : Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks
    (adamsStateMatrixR c b bLead h fx r j)
    (adamsAlgMatrixQ c b bLead h fx fy r extrapFlag j)
    0 0

/-- Unfolding equation for `adamsHistoryBlockH`. -/
lemma adamsHistoryBlockH_def {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (r : ℕ) (extrapFlag : Bool) (j : Fin (d + 1)) :
    adamsHistoryBlockH c b bLead h fx fy r extrapFlag j =
      Matrix.fromBlocks
        (adamsStateMatrixR c b bLead h fx r j)
        (adamsAlgMatrixQ c b bLead h fx fy r extrapFlag j)
        0 0 := rfl

/-- Left-hand DAE step matrix $K_{\mathrm{extrap}} = \begin{bmatrix} I & 0 \\ g_x & g_y
\end{bmatrix}$ (`eq:adams:lin:aug`, `psastab.tex:1697`) under extrapolation interfacing. -/
@[expose] def adamsExtrapLeadMatrixK {m n R : Type*} [DecidableEq m] [Zero R] [One R]
    (gx : Matrix n m R) (gy : Matrix n n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks 1 0 gx gy

/-- Unfolding equation for `adamsExtrapLeadMatrixK`. -/
lemma adamsExtrapLeadMatrixK_def {m n R : Type*} [DecidableEq m] [Zero R] [One R]
    (gx : Matrix n m R) (gy : Matrix n n R) :
    adamsExtrapLeadMatrixK gx gy = Matrix.fromBlocks 1 0 gx gy := rfl

/-- Corrected left-hand DAE step matrix
$K_{\mathrm{perf}} = \begin{bmatrix} I & -(h b_{d+1}) P_r f_y \\ g_x & g_y \end{bmatrix}$
required under perfect interfacing ($\tilde{y}_{\mathrm{int}} = \tilde{y}_{n+1}$), replacing the
extrapolation block `0` in `psastab.tex:1697`. -/
@[expose] def adamsPerfectLeadMatrixK {m n R : Type*}
    [Fintype m] [DecidableEq m] [CommRing R]
    (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (gx : Matrix n m R) (gy : Matrix n n R) (r : ℕ) : Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks 1 (-((h * bLead) • (heunPolyMatrix (h * bLead) fx r * fy))) gx gy

/-- Unfolding equation for `adamsPerfectLeadMatrixK`. -/
lemma adamsPerfectLeadMatrixK_def {m n R : Type*}
    [Fintype m] [DecidableEq m] [CommRing R]
    (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (gx : Matrix n m R) (gy : Matrix n n R) (r : ℕ) :
    adamsPerfectLeadMatrixK bLead h fx fy gx gy r =
      Matrix.fromBlocks 1 (-((h * bLead) • (heunPolyMatrix (h * bLead) fx r * fy))) gx gy := rfl

private lemma linAdamsIterate_lag_eq_sum {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (dxHist : Fin (d + 1) → (m → R)) (dyHist : Fin (d + 1) → (n → R)) (dyInt : n → R)
    (r : ℕ) :
    linAdamsIterate c b bLead h fx fy dxHist dyHist dyInt (r + 1) =
      ∑ j : Fin (d + 1),
        (adamsStateMatrixR c b bLead h fx r j *ᵥ dxHist j.rev +
          adamsAlgMatrixQ c b bLead h fx fy r false j *ᵥ dyHist j.rev) +
        (h * bLead) • (heunPolyMatrix (h * bLead) fx r *ᵥ (fy *ᵥ dyInt)) := by
  rw [linAdamsIterate_succ_eq]
  have hrev_last : (Fin.last d : Fin (d + 1)) = (0 : Fin (d + 1)).rev := by
    ext
    simp
  have hsum_R :
      (heunPolyMatrix (h * bLead) fx r + ((h * bLead) • fx) ^ (r + 1)) *ᵥ dxHist (Fin.last d) +
        h • ∑ j : Fin (d + 1),
          ((b j • heunPolyMatrix (h * bLead) fx r + c j • ((h * bLead) • fx) ^ (r + 1)) *ᵥ
            (fx *ᵥ dxHist j)) =
        ∑ j : Fin (d + 1), adamsStateMatrixR c b bLead h fx r j *ᵥ dxHist j.rev := by
    rw [← Equiv.sum_comp Fin.revPerm
      (fun j ↦ adamsStateMatrixR c b bLead h fx r j *ᵥ dxHist j.rev)]
    simp only [Fin.revPerm_apply, adamsStateMatrixR_def, Matrix.add_mulVec, Fin.rev_rev,
      Finset.sum_add_distrib]
    have hite :
        ∑ j : Fin (d + 1),
            (if j.rev = 0 then heunPolyMatrix (h * bLead) fx r + ((h * bLead) • fx) ^ (r + 1)
              else 0) *ᵥ dxHist j =
          (heunPolyMatrix (h * bLead) fx r + ((h * bLead) • fx) ^ (r + 1)) *ᵥ
            dxHist (Fin.last d) := by
      have hperm : ∀ j : Fin (d + 1),
          (if j.rev = 0 then heunPolyMatrix (h * bLead) fx r + ((h * bLead) • fx) ^ (r + 1)
            else 0) *ᵥ dxHist j =
            if j = Fin.last d then
              (heunPolyMatrix (h * bLead) fx r + ((h * bLead) • fx) ^ (r + 1)) *ᵥ
                dxHist (Fin.last d)
            else 0 := by
        intro j
        by_cases hj : j = Fin.last d
        · subst hj
          have hrev_zero : (Fin.last d : Fin (d + 1)).rev = 0 := by
            rw [hrev_last, Fin.rev_rev]
          rw [hrev_zero]
          simp
        · have hne : j.rev ≠ 0 := by
            intro h0
            apply hj
            have := congrArg Fin.rev h0
            rwa [Fin.rev_rev, ← hrev_last] at this
          rw [ite_eq_right_iff.mpr (fun h0 ↦ False.elim (hne h0)),
            ite_eq_right_iff.mpr (fun h0 ↦ False.elim (hj h0)), Matrix.zero_mulVec]
      simp_rw [hperm, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    have hsum_terms :
        ∑ x : Fin (d + 1),
            (h • ((b x • heunPolyMatrix (h * bLead) fx r + c x • ((h * bLead) • fx) ^ (r + 1)) *
              fx)) *ᵥ dxHist x =
          h • ∑ x : Fin (d + 1),
            (b x • heunPolyMatrix (h * bLead) fx r + c x • ((h * bLead) • fx) ^ (r + 1)) *ᵥ
              (fx *ᵥ dxHist x) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    have hsum_add :
        h • (∑ x : Fin (d + 1), (b x • heunPolyMatrix (h * bLead) fx r) *ᵥ (fx *ᵥ dxHist x) +
            ∑ x : Fin (d + 1), (c x • ((h * bLead) • fx) ^ (r + 1)) *ᵥ (fx *ᵥ dxHist x)) =
          h • ∑ x : Fin (d + 1),
            (b x • heunPolyMatrix (h * bLead) fx r + c x • ((h * bLead) • fx) ^ (r + 1)) *ᵥ
              (fx *ᵥ dxHist x) := by
      rw [← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Matrix.add_mulVec]
    rw [hite, hsum_terms, hsum_add, Matrix.add_mulVec, add_comm]
  have hsum_Q :
      h • ∑ j : Fin (d + 1),
          ((b j • heunPolyMatrix (h * bLead) fx r + c j • ((h * bLead) • fx) ^ (r + 1)) *ᵥ
            (fy *ᵥ dyHist j)) =
        ∑ j : Fin (d + 1), adamsAlgMatrixQ c b bLead h fx fy r false j *ᵥ dyHist j.rev := by
    rw [← Equiv.sum_comp Fin.revPerm
      (fun j ↦ adamsAlgMatrixQ c b bLead h fx fy r false j *ᵥ dyHist j.rev)]
    simp only [Fin.revPerm_apply, Fin.rev_rev, adamsAlgMatrixQ_def, Bool.false_and,
      Bool.false_eq_true, ite_false, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  have hsplit :
      h • ∑ j : Fin (d + 1),
          (b j • heunPolyMatrix (h * bLead) fx r + c j • ((h * bLead) • fx) ^ (r + 1)) *ᵥ
            (fx *ᵥ dxHist j + fy *ᵥ dyHist j) =
        h • ∑ j : Fin (d + 1),
          (b j • heunPolyMatrix (h * bLead) fx r + c j • ((h * bLead) • fx) ^ (r + 1)) *ᵥ
            (fx *ᵥ dxHist j) +
        h • ∑ j : Fin (d + 1),
          (b j • heunPolyMatrix (h * bLead) fx r + c j • ((h * bLead) • fx) ^ (r + 1)) *ᵥ
            (fy *ᵥ dyHist j) := by
    simp only [Matrix.mulVec_add, Finset.sum_add_distrib, smul_add]
  rw [hsplit]
  calc
    (heunPolyMatrix (h * bLead) fx r + ((h * bLead) • fx) ^ (r + 1)) *ᵥ dxHist (Fin.last d) +
        (h • ∑ j : Fin (d + 1),
            (b j • heunPolyMatrix (h * bLead) fx r + c j • ((h * bLead) • fx) ^ (r + 1)) *ᵥ
              (fx *ᵥ dxHist j) +
          h • ∑ j : Fin (d + 1),
            (b j • heunPolyMatrix (h * bLead) fx r + c j • ((h * bLead) • fx) ^ (r + 1)) *ᵥ
              (fy *ᵥ dyHist j)) +
        (h * bLead) • (heunPolyMatrix (h * bLead) fx r *ᵥ (fy *ᵥ dyInt))
      = ((heunPolyMatrix (h * bLead) fx r + ((h * bLead) • fx) ^ (r + 1)) *ᵥ dxHist (Fin.last d) +
            h • ∑ j : Fin (d + 1),
              (b j • heunPolyMatrix (h * bLead) fx r + c j • ((h * bLead) • fx) ^ (r + 1)) *ᵥ
                (fx *ᵥ dxHist j)) +
          (h • ∑ j : Fin (d + 1),
              (b j • heunPolyMatrix (h * bLead) fx r + c j • ((h * bLead) • fx) ^ (r + 1)) *ᵥ
                (fy *ᵥ dyHist j)) +
          (h * bLead) • (heunPolyMatrix (h * bLead) fx r *ᵥ (fy *ᵥ dyInt)) := by abel
    _ = ∑ j : Fin (d + 1), adamsStateMatrixR c b bLead h fx r j *ᵥ dxHist j.rev +
          ∑ j : Fin (d + 1), adamsAlgMatrixQ c b bLead h fx fy r false j *ᵥ dyHist j.rev +
          (h * bLead) • (heunPolyMatrix (h * bLead) fx r *ᵥ (fy *ᵥ dyInt)) := by
        rw [hsum_R, hsum_Q]
    _ = ∑ j : Fin (d + 1),
            (adamsStateMatrixR c b bLead h fx r j *ᵥ dxHist j.rev +
              adamsAlgMatrixQ c b bLead h fx fy r false j *ᵥ dyHist j.rev) +
          (h * bLead) • (heunPolyMatrix (h * bLead) fx r *ᵥ (fy *ᵥ dyInt)) := by
        rw [← Finset.sum_add_distrib]

/-- Augmented $(d + 1)$-step DAE block equivalence (`eq:adams:lin:aug`, Appendix B) under
extrapolation ($\tilde{y}_{\mathrm{int}} = \tilde{y}_n$):
$$K_{\mathrm{extrap}} \mathbf{z}_{n+1} = \sum_{j=0}^{d} H_j^{\mathrm{extrap}} \mathbf{z}_{n-j}$$
for all orders $k = d + 1 \ge 1$. -/
theorem linAdamsAugmented_extrap_iff {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (gx : Matrix n m R) (gy : Matrix n n R) (r : ℕ)
    (dxNext : m → R) (dyNext : n → R)
    (dxLag : Fin (d + 1) → (m → R)) (dyLag : Fin (d + 1) → (n → R)) :
    (dxNext = linAdamsIterate c b bLead h fx fy
        (fun idx ↦ dxLag idx.rev) (fun idx ↦ dyLag idx.rev) (dyLag 0) (r + 1) ∧
      gx *ᵥ dxNext + gy *ᵥ dyNext = 0) ↔
      adamsExtrapLeadMatrixK gx gy *ᵥ Sum.elim dxNext dyNext =
        ∑ j : Fin (d + 1),
          adamsHistoryBlockH c b bLead h fx fy r true j *ᵥ Sum.elim (dxLag j) (dyLag j) := by
  rw [linAdamsIterate_lag_eq_sum]
  simp only [Fin.rev_rev]
  rw [adamsExtrapLeadMatrixK_def, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.one_mulVec]
  have hrhs :
      (∑ j : Fin (d + 1),
          adamsHistoryBlockH c b bLead h fx fy r true j *ᵥ Sum.elim (dxLag j) (dyLag j)) =
        Sum.elim
          ((∑ j : Fin (d + 1),
              (adamsStateMatrixR c b bLead h fx r j *ᵥ dxLag j +
                adamsAlgMatrixQ c b bLead h fx fy r false j *ᵥ dyLag j)) +
            (h * bLead) • (heunPolyMatrix (h * bLead) fx r *ᵥ (fy *ᵥ dyLag 0)))
          (0 : n → R) := by
    ext row
    rcases row with i | l
    · simp only [Finset.sum_apply, adamsHistoryBlockH_def, Matrix.fromBlocks_mulVec,
        Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, adamsAlgMatrixQ_def,
        Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, add_zero,
        Matrix.add_mulVec, Finset.sum_add_distrib]
      have hterm0 :
          (∑ x : Fin (d + 1),
              ((if decide (x = 0) = true then
                  (h * bLead) • (heunPolyMatrix (h * bLead) fx r * fy) else 0) *ᵥ
                fun x_1 ↦ dyLag x x_1) i) =
            ((h * bLead) • (heunPolyMatrix (h * bLead) fx r *ᵥ (fy *ᵥ dyLag 0))) i := by
        have hif : ∀ x : Fin (d + 1),
            ((if decide (x = 0) = true then
                (h * bLead) • (heunPolyMatrix (h * bLead) fx r * fy) else 0) *ᵥ
              fun x_1 ↦ dyLag x x_1) i =
              if x = 0 then
                ((h * bLead) • (heunPolyMatrix (h * bLead) fx r *ᵥ (fy *ᵥ dyLag 0))) i
              else 0 := by
          intro x
          by_cases hx : x = 0
          · subst hx
            simp [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
          · simp [hx]
        simp_rw [hif, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      rw [hterm0]
      abel
    · simp [adamsHistoryBlockH_def, Matrix.fromBlocks_mulVec]
  rw [hrhs]
  constructor
  · rintro ⟨hdx, halg⟩
    ext row
    rcases row with i | l
    · simpa using congrFun hdx i
    · simpa using congrFun halg l
  · intro hblk
    refine ⟨funext fun i ↦ ?_, funext fun l ↦ ?_⟩
    · simpa using congrFun hblk (Sum.inl i)
    · simpa using congrFun hblk (Sum.inr l)

/-- Augmented $(d + 1)$-step DAE block equivalence (`eq:adams:lin:aug`, Appendix B) under
perfect interfacing ($\tilde{y}_{\mathrm{int}} = \tilde{y}_{n+1}$), using the corrected lead
matrix $K_{\mathrm{perf}}$:
$$K_{\mathrm{perf}} \mathbf{z}_{n+1} = \sum_{j=0}^{d} H_j^{\mathrm{perf}} \mathbf{z}_{n-j}$$
for all orders $k = d + 1 \ge 1$. -/
theorem linAdamsAugmented_perfect_iff {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (gx : Matrix n m R) (gy : Matrix n n R) (r : ℕ)
    (dxNext : m → R) (dyNext : n → R)
    (dxLag : Fin (d + 1) → (m → R)) (dyLag : Fin (d + 1) → (n → R)) :
    (dxNext = linAdamsIterate c b bLead h fx fy
        (fun idx ↦ dxLag idx.rev) (fun idx ↦ dyLag idx.rev) dyNext (r + 1) ∧
      gx *ᵥ dxNext + gy *ᵥ dyNext = 0) ↔
      adamsPerfectLeadMatrixK bLead h fx fy gx gy r *ᵥ Sum.elim dxNext dyNext =
        ∑ j : Fin (d + 1),
          adamsHistoryBlockH c b bLead h fx fy r false j *ᵥ Sum.elim (dxLag j) (dyLag j) := by
  rw [linAdamsIterate_lag_eq_sum]
  simp only [Fin.rev_rev]
  rw [adamsPerfectLeadMatrixK_def, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.one_mulVec, Matrix.neg_mulVec,
    Matrix.smul_mulVec]
  have hrhs :
      (∑ j : Fin (d + 1),
          adamsHistoryBlockH c b bLead h fx fy r false j *ᵥ Sum.elim (dxLag j) (dyLag j)) =
        Sum.elim
          (∑ j : Fin (d + 1),
            (adamsStateMatrixR c b bLead h fx r j *ᵥ dxLag j +
              adamsAlgMatrixQ c b bLead h fx fy r false j *ᵥ dyLag j))
          (0 : n → R) := by
    ext row
    rcases row with i | l
    · simp only [Finset.sum_apply, adamsHistoryBlockH_def, Matrix.fromBlocks_mulVec,
        Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_add_distrib]
    · simp [adamsHistoryBlockH_def, Matrix.fromBlocks_mulVec]
  rw [hrhs]
  constructor
  · rintro ⟨hdx, halg⟩
    ext row
    rcases row with i | l
    · have hi := congrFun hdx i
      simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_mulVec] at hi ⊢
      linear_combination hi
    · simpa using congrFun halg l
  · intro hblk
    refine ⟨funext fun i ↦ ?_, funext fun l ↦ ?_⟩
    · have hi := congrFun hblk (Sum.inl i)
      simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_mulVec] at hi ⊢
      linear_combination hi
    · simpa using congrFun hblk (Sum.inr l)

-- ### Companion-Pencil Linearization of k-Step Difference Equations (Appendix B, eq:difference)

/-- Left-hand companion matrix $\mathcal{E}$ (`eq:difference`, `psastab.tex:1743`) for a
$(d + 1)$-step linear matrix difference equation
$K \mathbf{x}_{n+1} = \sum_{j=0}^{d-1} H_j \mathbf{x}_{n-j} + H_d \mathbf{x}_{n-d}$
acting on stacked history vectors $\mathbf{y} : \mathrm{Fin}(d + 1) \times w \to R$ ($k = d + 1
\ge 1$). For $k = 1$ ($d = 0$), $\mathcal{E}$ simplifies to block $\mathrm{diag}(\emptyset, K)$. -/
@[expose] def companionPencilE {w R : Type*} [DecidableEq w] [CommRing R] {d : ℕ}
    (K : Matrix w w R) (Hinit : Fin d → Matrix w w R) :
    Matrix ((Fin d × w) ⊕ w) (Fin (d + 1) × w) R :=
  Matrix.of fun row col ↦
    match row with
    | Sum.inl ⟨j, a⟩ => if col = (Fin.succ j, a) then 1 else 0
    | Sum.inr a =>
      if h0 : col.1 = 0 then K a col.2
      else -(Hinit ⟨(col.1 : ℕ) - 1, by omega⟩ a col.2)

/-- Unfolding equation for `companionPencilE`. -/
lemma companionPencilE_def {w R : Type*} [DecidableEq w] [CommRing R] {d : ℕ}
    (K : Matrix w w R) (Hinit : Fin d → Matrix w w R) :
    companionPencilE K Hinit = Matrix.of fun row col ↦
      match row with
      | Sum.inl ⟨j, a⟩ => if col = (Fin.succ j, a) then 1 else 0
      | Sum.inr a =>
        if h0 : col.1 = 0 then K a col.2
        else -(Hinit ⟨(col.1 : ℕ) - 1, by omega⟩ a col.2) := rfl

/-- Right-hand companion matrix $\mathcal{A}$ (`eq:difference`, `psastab.tex:1749`) for a
$(d + 1)$-step linear matrix difference equation ($k = d + 1 \ge 1$). -/
@[expose] def companionPencilA {w R : Type*} [DecidableEq w] [CommRing R] {d : ℕ}
    (Hlast : Matrix w w R) :
    Matrix ((Fin d × w) ⊕ w) (Fin (d + 1) × w) R :=
  Matrix.of fun row col ↦
    match row with
    | Sum.inl ⟨j, a⟩ => if col = (Fin.castSucc j, a) then 1 else 0
    | Sum.inr a => if col.1 = Fin.last d then Hlast a col.2 else 0

/-- Unfolding equation for `companionPencilA`. -/
lemma companionPencilA_def {w R : Type*} [DecidableEq w] [CommRing R] {d : ℕ}
    (Hlast : Matrix w w R) :
    companionPencilA Hlast = Matrix.of fun row col ↦
      match row with
      | Sum.inl ⟨j, a⟩ => if col = (Fin.castSucc j, a) then 1 else 0
      | Sum.inr a => if col.1 = Fin.last d then Hlast a col.2 else 0 := rfl

private lemma companionPencilE_mulVec {w R : Type*} [Fintype w] [DecidableEq w] [CommRing R]
    {d : ℕ} (K : Matrix w w R) (Hinit : Fin d → Matrix w w R)
    (y : Fin (d + 1) × w → R) :
    companionPencilE K Hinit *ᵥ y =
      Sum.elim
        (fun p : Fin d × w ↦ y (Fin.succ p.1, p.2))
        (fun a : w ↦
          (K *ᵥ fun b ↦ y (0, b)) a -
            ∑ j : Fin d, (Hinit j *ᵥ fun b ↦ y (Fin.succ j, b)) a) := by
  ext row
  rcases row with ⟨j, a⟩ | a
  · simp [companionPencilE_def, Matrix.mulVec, dotProduct]
  · simp only [companionPencilE_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr]
    rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib]

private lemma companionPencilA_mulVec {w R : Type*} [Fintype w] [DecidableEq w] [CommRing R]
    {d : ℕ} (Hlast : Matrix w w R) (y : Fin (d + 1) × w → R) :
    companionPencilA Hlast *ᵥ y =
      Sum.elim
        (fun p : Fin d × w ↦ y (Fin.castSucc p.1, p.2))
        (fun a : w ↦ (Hlast *ᵥ fun b ↦ y (Fin.last d, b)) a) := by
  ext row
  rcases row with ⟨j, a⟩ | a
  · simp [companionPencilA_def, Matrix.mulVec, dotProduct]
  · simp only [companionPencilA_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr]
    rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    simp

/-- First-order companion linearization theorem (`eq:difference`, Appendix B):
for every order $k = d + 1 \ge 1$, the first-order system $\mathcal{E} \mathbf{y}_{n+1} =
\mathcal{A} \mathbf{y}_n$ is equivalent to the history-shift conditions
$\mathbf{y}_{n+1}^{[j+1]} = \mathbf{y}_n^{[j]}$ ($0 \le j < d$) together with the $(d + 1)$-step
recurrence
$K \mathbf{y}_{n+1}^{[0]} = \sum_{j=0}^{d-1} H_j \mathbf{y}_{n+1}^{[j+1]} +
H_d \mathbf{y}_n^{[d]}$. -/
theorem companionPencil_step_iff {w R : Type*} [Fintype w] [DecidableEq w] [CommRing R] {d : ℕ}
    (K : Matrix w w R) (Hinit : Fin d → Matrix w w R) (Hlast : Matrix w w R)
    (yNext yCurr : Fin (d + 1) × w → R) :
    companionPencilE K Hinit *ᵥ yNext = companionPencilA Hlast *ᵥ yCurr ↔
      (∀ (j : Fin d) (a : w), yNext (Fin.succ j, a) = yCurr (Fin.castSucc j, a)) ∧
        (K *ᵥ fun b ↦ yNext (0, b)) =
          (∑ j : Fin d, Hinit j *ᵥ fun b ↦ yNext (Fin.succ j, b)) +
            (Hlast *ᵥ fun b ↦ yCurr (Fin.last d, b)) := by
  rw [companionPencilE_mulVec, companionPencilA_mulVec]
  constructor
  · intro h
    refine ⟨fun j a ↦ ?_, funext fun a ↦ ?_⟩
    · simpa using congrFun h (Sum.inl (j, a))
    · have ha := congrFun h (Sum.inr a)
      simp only [Sum.elim_inr, Pi.add_apply, Finset.sum_apply] at ha ⊢
      linear_combination ha
  · rintro ⟨hshift, hrec⟩
    ext row
    rcases row with ⟨j, a⟩ | a
    · exact hshift j a
    · have ha := congrFun hrec a
      simp only [Sum.elim_inr, Pi.add_apply, Finset.sum_apply] at ha ⊢
      linear_combination ha

/-- Characteristic root equivalence for the companion pencil $z \mathcal{E} - \mathcal{A}$
(`psastab.tex:1051`) of order $k = d + 1 \ge 1$: for any $z \in R$ and stacked vector $v$,
$(z \mathcal{E} - \mathcal{A}) v = 0$ if and only if $v^{[j]} = z^{d - j} v^{[d]}$ for every
$j \in \mathrm{Fin}(d + 1)$ and the $(d + 1)$-th degree matrix pencil annihilates $v^{[d]}$:
$$\left(z^{d+1} K - \sum_{j=0}^{d-1} z^{d-j} H_j - H_d\right) v^{[d]} = 0.$$
At $k = 1$ ($d = 0$), this reduces directly to $(z K - H_0) v^{[0]} = 0$. -/
theorem companionPencil_eig_iff {w R : Type*} [Fintype w] [DecidableEq w] [CommRing R] {d : ℕ}
    (K : Matrix w w R) (Hinit : Fin d → Matrix w w R) (Hlast : Matrix w w R)
    (z : R) (v : Fin (d + 1) × w → R) :
    (z • companionPencilE K Hinit - companionPencilA Hlast) *ᵥ v = 0 ↔
      (∀ (j : Fin (d + 1)) (a : w),
          v (j, a) = z ^ (d - (j : ℕ)) * v (Fin.last d, a)) ∧
        (z ^ (d + 1) • K -
            (∑ j : Fin d, z ^ (d - (j : ℕ)) • Hinit j) - Hlast) *ᵥ
          (fun b ↦ v (Fin.last d, b)) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero, companionPencilE_mulVec,
    companionPencilA_mulVec]
  have hshift_iff :
      (∀ (j : Fin d) (a : w), z * v (Fin.succ j, a) = v (Fin.castSucc j, a)) ↔
        (∀ (j : Fin (d + 1)) (a : w),
          v (j, a) = z ^ (d - (j : ℕ)) * v (Fin.last d, a)) := by
    constructor
    · intro h j a
      rcases j with ⟨k, hk⟩
      have hdesc : ∀ m : ℕ, (hm : m ≤ d) →
          v (⟨d - m, by omega⟩, a) = z ^ m * v (Fin.last d, a) := by
        intro m
        induction m with
        | zero =>
          intro _
          have hlast : (⟨d - 0, by omega⟩ : Fin (d + 1)) = Fin.last d := by
            ext
            simp
          rw [hlast]
          simp
        | succ m ih =>
          intro hm
          have hm' : m ≤ d := by omega
          have hidx_lt : d - (m + 1) < d := by omega
          have hstep := h ⟨d - (m + 1), hidx_lt⟩ a
          have hcast_eq :
              Fin.castSucc (⟨d - (m + 1), hidx_lt⟩ : Fin d) =
                (⟨d - (m + 1), by omega⟩ : Fin (d + 1)) := rfl
          have hsucc_eq :
              Fin.succ (⟨d - (m + 1), hidx_lt⟩ : Fin d) =
                (⟨d - m, by omega⟩ : Fin (d + 1)) := by
            ext
            dsimp
            omega
          rw [hcast_eq, hsucc_eq] at hstep
          rw [← hstep, ih hm', pow_succ', mul_assoc]
      have hspec := hdesc (d - k) (by omega)
      have hfin_eq : (⟨d - (d - k), by omega⟩ : Fin (d + 1)) = ⟨k, hk⟩ := by
        ext
        dsimp
        omega
      rwa [hfin_eq] at hspec
    · intro hpow j a
      rw [hpow (Fin.succ j) a, hpow (Fin.castSucc j) a, Fin.val_succ, Fin.val_castSucc]
      have hle : (j : ℕ) + 1 ≤ d := j.isLt
      have hexp : d - (j : ℕ) = (d - ((j : ℕ) + 1)) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
  constructor
  · intro h
    have htop : ∀ (j : Fin d) (a : w), z * v (Fin.succ j, a) = v (Fin.castSucc j, a) := by
      intro j a
      simpa using congrFun h (Sum.inl (j, a))
    have hpow := hshift_iff.mp htop
    refine ⟨hpow, ?_⟩
    ext a
    have hbot := congrFun h (Sum.inr a)
    simp only [Pi.smul_apply, Sum.elim_inr, smul_eq_mul, Pi.zero_apply,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Finset.sum_apply,
      Pi.sub_apply] at hbot ⊢
    have hv0 : (fun b ↦ v (0, b)) = z ^ d • (fun b ↦ v (Fin.last d, b)) := by
      ext b
      simpa using hpow 0 b
    have hvsucc : ∀ j : Fin d,
        (fun b ↦ v (Fin.succ j, b)) =
          z ^ (d - 1 - (j : ℕ)) • (fun b ↦ v (Fin.last d, b)) := by
      intro j
      ext b
      have hp := hpow (Fin.succ j) b
      simp only [Fin.val_succ, Pi.smul_apply, smul_eq_mul] at hp ⊢
      have hexp : d - ((j : ℕ) + 1) = d - 1 - (j : ℕ) := by omega
      rwa [hexp] at hp
    rw [hv0, Matrix.mulVec_smul] at hbot
    simp_rw [hvsucc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hbot
    have hpow_top : z * (z ^ d * (K *ᵥ fun b ↦ v (Fin.last d, b)) a) =
        z ^ (d + 1) * (K *ᵥ fun b ↦ v (Fin.last d, b)) a := by
      rw [← mul_assoc, ← pow_succ']
    have hpow_mid :
        z * ∑ j : Fin d,
            z ^ (d - 1 - (j : ℕ)) * (Hinit j *ᵥ fun b ↦ v (Fin.last d, b)) a =
          ∑ j : Fin d,
            z ^ (d - (j : ℕ)) * (Hinit j *ᵥ fun b ↦ v (Fin.last d, b)) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt : (j : ℕ) < d := j.isLt
      have hexp : d - (j : ℕ) = (d - 1 - (j : ℕ)) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
    rw [mul_sub, hpow_top, hpow_mid] at hbot
    linear_combination hbot
  · rintro ⟨hpow, heig⟩
    have htop := hshift_iff.mpr hpow
    ext row
    rcases row with ⟨j, a⟩ | a
    · simpa using htop j a
    · have ha := congrFun heig a
      simp only [Pi.smul_apply, Sum.elim_inr, smul_eq_mul, Pi.zero_apply,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Finset.sum_apply,
        Pi.sub_apply] at ha ⊢
      have hv0 : (fun b ↦ v (0, b)) = z ^ d • (fun b ↦ v (Fin.last d, b)) := by
        ext b
        simpa using hpow 0 b
      have hvsucc : ∀ j : Fin d,
          (fun b ↦ v (Fin.succ j, b)) =
            z ^ (d - 1 - (j : ℕ)) • (fun b ↦ v (Fin.last d, b)) := by
        intro j
        ext b
        have hp := hpow (Fin.succ j) b
        simp only [Fin.val_succ, Pi.smul_apply, smul_eq_mul] at hp ⊢
        have hexp : d - ((j : ℕ) + 1) = d - 1 - (j : ℕ) := by omega
        rwa [hexp] at hp
      rw [hv0, Matrix.mulVec_smul]
      simp_rw [hvsucc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hpow_top : z * (z ^ d * (K *ᵥ fun b ↦ v (Fin.last d, b)) a) =
          z ^ (d + 1) * (K *ᵥ fun b ↦ v (Fin.last d, b)) a := by
        rw [← mul_assoc, ← pow_succ']
      have hpow_mid :
          z * ∑ j : Fin d,
              z ^ (d - 1 - (j : ℕ)) * (Hinit j *ᵥ fun b ↦ v (Fin.last d, b)) a =
            ∑ j : Fin d,
              z ^ (d - (j : ℕ)) * (Hinit j *ᵥ fun b ↦ v (Fin.last d, b)) a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlt : (j : ℕ) < d := j.isLt
        have hexp : d - (j : ℕ) = (d - 1 - (j : ℕ)) + 1 := by omega
        rw [hexp, pow_succ', mul_assoc]
      rw [mul_sub, hpow_top, hpow_mid]
      linear_combination ha

-- ### End-to-End Adams-Bashforth Companion Pencil Bridge (eq:difference) and k = 1 Heun Match

/-- End-to-end equivalence connecting a $(d + 1)$-step linearized Adams-Bashforth DAE step under
extrapolation ($\tilde{y}_{\mathrm{int}} = \tilde{y}_n$) with the companion-pencil first-order
system $\mathcal{E} \mathbf{y}_{n+1} = \mathcal{A} \mathbf{y}_n$ (`eq:difference`). -/
theorem linAdamsBlockStep_extrap_iff {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (gx : Matrix n m R) (gy : Matrix n n R) (r : ℕ)
    (dxNext : m → R) (dyNext : n → R)
    (dxLag : Fin (d + 1) → (m → R)) (dyLag : Fin (d + 1) → (n → R)) :
    (dxNext = linAdamsIterate c b bLead h fx fy
        (fun idx ↦ dxLag idx.rev) (fun idx ↦ dyLag idx.rev) (dyLag 0) (r + 1) ∧
      gx *ᵥ dxNext + gy *ᵥ dyNext = 0) ↔
      companionPencilE (adamsExtrapLeadMatrixK gx gy)
          (fun j : Fin d ↦ adamsHistoryBlockH c b bLead h fx fy r true (Fin.castSucc j)) *ᵥ
          (fun p : Fin (d + 1) × (m ⊕ n) ↦
            match p.1 with
            | ⟨0, _⟩ => Sum.elim dxNext dyNext p.2
            | ⟨i + 1, hi⟩ => Sum.elim (dxLag ⟨i, by omega⟩) (dyLag ⟨i, by omega⟩) p.2) =
        companionPencilA
            (adamsHistoryBlockH c b bLead h fx fy r true (Fin.last d)) *ᵥ
          (fun p : Fin (d + 1) × (m ⊕ n) ↦ Sum.elim (dxLag p.1) (dyLag p.1) p.2) := by
  rw [linAdamsAugmented_extrap_iff, companionPencil_step_iff]
  have hshift :
      ∀ (j : Fin d) (a : m ⊕ n),
        (match (Fin.succ j : Fin (d + 1)) with
          | ⟨0, _⟩ => Sum.elim dxNext dyNext a
          | ⟨i + 1, hi⟩ => Sum.elim (dxLag ⟨i, by omega⟩) (dyLag ⟨i, by omega⟩) a) =
        Sum.elim (dxLag (Fin.castSucc j)) (dyLag (Fin.castSucc j)) a := by
    intro j a
    rfl
  have hy0 :
      (fun a ↦
        (match (0 : Fin (d + 1)) with
          | ⟨0, _⟩ => Sum.elim dxNext dyNext a
          | ⟨i + 1, hi⟩ => Sum.elim (dxLag ⟨i, by omega⟩) (dyLag ⟨i, by omega⟩) a)) =
        Sum.elim dxNext dyNext := rfl
  have hsum :
      (∑ j : Fin d,
          adamsHistoryBlockH c b bLead h fx fy r true (Fin.castSucc j) *ᵥ
            fun a ↦
              (match (Fin.succ j : Fin (d + 1)) with
                | ⟨0, _⟩ => Sum.elim dxNext dyNext a
                | ⟨i + 1, hi⟩ => Sum.elim (dxLag ⟨i, by omega⟩) (dyLag ⟨i, by omega⟩) a)) +
          adamsHistoryBlockH c b bLead h fx fy r true (Fin.last d) *ᵥ
            Sum.elim (dxLag (Fin.last d)) (dyLag (Fin.last d)) =
        ∑ j : Fin (d + 1),
          adamsHistoryBlockH c b bLead h fx fy r true j *ᵥ Sum.elim (dxLag j) (dyLag j) := by
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [hy0, hsum]
  exact ⟨fun hx ↦ ⟨hshift, hx⟩, fun hboth ↦ hboth.2⟩

/-- End-to-end equivalence connecting a $(d + 1)$-step linearized Adams-Bashforth DAE step under
perfect interfacing ($\tilde{y}_{\mathrm{int}} = \tilde{y}_{n+1}$) with the corrected
companion-pencil system $\mathcal{E}_{\mathrm{perf}} \mathbf{y}_{n+1} = \mathcal{A} \mathbf{y}_n$
(`eq:difference`, `eq:adams:lin:aug`). -/
theorem linAdamsBlockStep_perfect_iff {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R] {d : ℕ}
    (c b : Fin (d + 1) → R) (bLead h : R) (fx : Matrix m m R) (fy : Matrix m n R)
    (gx : Matrix n m R) (gy : Matrix n n R) (r : ℕ)
    (dxNext : m → R) (dyNext : n → R)
    (dxLag : Fin (d + 1) → (m → R)) (dyLag : Fin (d + 1) → (n → R)) :
    (dxNext = linAdamsIterate c b bLead h fx fy
        (fun idx ↦ dxLag idx.rev) (fun idx ↦ dyLag idx.rev) dyNext (r + 1) ∧
      gx *ᵥ dxNext + gy *ᵥ dyNext = 0) ↔
      companionPencilE (adamsPerfectLeadMatrixK bLead h fx fy gx gy r)
          (fun j : Fin d ↦ adamsHistoryBlockH c b bLead h fx fy r false (Fin.castSucc j)) *ᵥ
          (fun p : Fin (d + 1) × (m ⊕ n) ↦
            match p.1 with
            | ⟨0, _⟩ => Sum.elim dxNext dyNext p.2
            | ⟨i + 1, hi⟩ => Sum.elim (dxLag ⟨i, by omega⟩) (dyLag ⟨i, by omega⟩) p.2) =
        companionPencilA
            (adamsHistoryBlockH c b bLead h fx fy r false (Fin.last d)) *ᵥ
          (fun p : Fin (d + 1) × (m ⊕ n) ↦ Sum.elim (dxLag p.1) (dyLag p.1) p.2) := by
  rw [linAdamsAugmented_perfect_iff, companionPencil_step_iff]
  have hshift :
      ∀ (j : Fin d) (a : m ⊕ n),
        (match (Fin.succ j : Fin (d + 1)) with
          | ⟨0, _⟩ => Sum.elim dxNext dyNext a
          | ⟨i + 1, hi⟩ => Sum.elim (dxLag ⟨i, by omega⟩) (dyLag ⟨i, by omega⟩) a) =
        Sum.elim (dxLag (Fin.castSucc j)) (dyLag (Fin.castSucc j)) a := by
    intro j a
    rfl
  have hy0 :
      (fun a ↦
        (match (0 : Fin (d + 1)) with
          | ⟨0, _⟩ => Sum.elim dxNext dyNext a
          | ⟨i + 1, hi⟩ => Sum.elim (dxLag ⟨i, by omega⟩) (dyLag ⟨i, by omega⟩) a)) =
        Sum.elim dxNext dyNext := rfl
  have hsum :
      (∑ j : Fin d,
          adamsHistoryBlockH c b bLead h fx fy r false (Fin.castSucc j) *ᵥ
            fun a ↦
              (match (Fin.succ j : Fin (d + 1)) with
                | ⟨0, _⟩ => Sum.elim dxNext dyNext a
                | ⟨i + 1, hi⟩ => Sum.elim (dxLag ⟨i, by omega⟩) (dyLag ⟨i, by omega⟩) a)) +
          adamsHistoryBlockH c b bLead h fx fy r false (Fin.last d) *ᵥ
            Sum.elim (dxLag (Fin.last d)) (dyLag (Fin.last d)) =
        ∑ j : Fin (d + 1),
          adamsHistoryBlockH c b bLead h fx fy r false j *ᵥ Sum.elim (dxLag j) (dyLag j) := by
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [hy0, hsum]
  exact ⟨fun hx ↦ ⟨hshift, hx⟩, fun hboth ↦ hboth.2⟩

/-- At $k = 1$ ($d = 0$, $c_0 = 1$, $b_0 = b_1 = 1/2$, $h = 2\alpha$), the $1$-step Adams-Bashforth
extrapolation pencil $z K_{\mathrm{extrap}} - H_0^{\mathrm{extrap}}$ equals `heunExtrapSparsePencil`
from `HeunPC.lean`. -/
theorem companionPencil_extrap_oneStep_eq_heun {m n R : Type*}
    [Fintype m] [DecidableEq m] [Field R] [CharZero R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (z : R) :
    z • adamsExtrapLeadMatrixK gx gy -
        adamsHistoryBlockH (d := 0) (fun _ ↦ (1 : R)) (fun _ ↦ (1 / 2 : R)) (1 / 2 : R)
          (2 * halfH) fx fy r true 0 =
      heunExtrapSparsePencil halfH fx fy gx gy r z := by
  have hhb : (2 * halfH) * (1 / 2 : R) = halfH := by ring
  have hpoly_diff :
      heunPolyMatrix halfH fx (r + 1) - heunPolyMatrix halfH fx r = (halfH • fx) ^ (r + 1) := by
    rw [heunPolyMatrix_def, heunPolyMatrix_def, Finset.sum_range_succ, add_sub_cancel_left]
  have hR0 :
      adamsStateMatrixR (d := 0) (fun _ ↦ (1 : R)) (fun _ ↦ (1 / 2 : R)) (1 / 2 : R)
          (2 * halfH) fx r 0 =
        1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx) := by
    rw [adamsStateMatrixR_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), hhb, one_smul]
    have hpow_add : heunPolyMatrix halfH fx r + (halfH • fx) ^ (r + 1) =
        heunPolyMatrix halfH fx (r + 1) := by
      rw [← hpoly_diff, add_sub_cancel]
    have hleft_smul : (2 * halfH) • (((1 / 2 : R) • heunPolyMatrix halfH fx r +
        (halfH • fx) ^ (r + 1)) * fx) =
        halfH • (heunPolyMatrix halfH fx r * fx) +
          (2 * halfH) • ((halfH • fx) ^ (r + 1) * fx) := by
      rw [Matrix.add_mul, smul_add, Matrix.smul_mul, smul_smul]
      congr 2
    have hright_smul : (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx) =
        (2 * halfH) • (heunPolyMatrix halfH fx r * fx) +
          (2 * halfH) • ((halfH • fx) ^ (r + 1) * fx) := by
      rw [← hpow_add, Matrix.add_mul, smul_add]
    have hsplit_Cr : (2 * halfH) • (heunPolyMatrix halfH fx r * fx) =
        halfH • (heunPolyMatrix halfH fx r * fx) +
          halfH • (heunPolyMatrix halfH fx r * fx) := by
      rw [← add_smul]
      congr 1
      ring
    rw [hleft_smul, hpow_add, hright_smul, hsplit_Cr, heunPolyMatrix_succ_right halfH fx r]
    abel
  have hQ0 :
      adamsAlgMatrixQ (d := 0) (fun _ ↦ (1 : R)) (fun _ ↦ (1 / 2 : R)) (1 / 2 : R)
          (2 * halfH) fx fy r true 0 =
        (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy) := by
    rw [adamsAlgMatrixQ_def, hhb, one_smul]
    simp only [Bool.true_and, decide_true, ↓reduceIte]
    have hpow_add : heunPolyMatrix halfH fx r + (halfH • fx) ^ (r + 1) =
        heunPolyMatrix halfH fx (r + 1) := by
      rw [← hpoly_diff, add_sub_cancel]
    have hleft_smul : (2 * halfH) • (((1 / 2 : R) • heunPolyMatrix halfH fx r +
        (halfH • fx) ^ (r + 1)) * fy) =
        halfH • (heunPolyMatrix halfH fx r * fy) +
          (2 * halfH) • ((halfH • fx) ^ (r + 1) * fy) := by
      rw [Matrix.add_mul, smul_add, Matrix.smul_mul, smul_smul]
      congr 2
    have hright_smul : (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy) =
        (2 * halfH) • (heunPolyMatrix halfH fx r * fy) +
          (2 * halfH) • ((halfH • fx) ^ (r + 1) * fy) := by
      rw [← hpow_add, Matrix.add_mul, smul_add]
    have hsplit_Cr : (2 * halfH) • (heunPolyMatrix halfH fx r * fy) =
        halfH • (heunPolyMatrix halfH fx r * fy) +
          halfH • (heunPolyMatrix halfH fx r * fy) := by
      rw [← add_smul]
      congr 1
      ring
    rw [hleft_smul, hright_smul, hsplit_Cr]
    abel
  rw [adamsExtrapLeadMatrixK_def, adamsHistoryBlockH_def, heunExtrapSparsePencil_def, hR0, hQ0]

/-- At $k = 1$ ($d = 0$, $c_0 = 1$, $b_0 = b_1 = 1/2$, $h = 2\alpha$), the $1$-step Adams-Bashforth
perfect-interfacing pencil $z K_{\mathrm{perf}} - H_0^{\mathrm{perf}}$ equals
`heunPerfectSparsePencil` from `HeunPC.lean`. -/
theorem companionPencil_perfect_oneStep_eq_heun {m n R : Type*}
    [Fintype m] [DecidableEq m] [Field R] [CharZero R]
    (halfH : R) (fx : Matrix m m R) (fy : Matrix m n R) (gx : Matrix n m R) (gy : Matrix n n R)
    (r : ℕ) (z : R) :
    z • adamsPerfectLeadMatrixK (1 / 2 : R) (2 * halfH) fx fy gx gy r -
        adamsHistoryBlockH (d := 0) (fun _ ↦ (1 : R)) (fun _ ↦ (1 / 2 : R)) (1 / 2 : R)
          (2 * halfH) fx fy r false 0 =
      heunPerfectSparsePencil halfH fx fy gx gy r z := by
  have hhb : (2 * halfH) * (1 / 2 : R) = halfH := by ring
  have hpoly_diff :
      heunPolyMatrix halfH fx (r + 1) - heunPolyMatrix halfH fx r = (halfH • fx) ^ (r + 1) := by
    rw [heunPolyMatrix_def, heunPolyMatrix_def, Finset.sum_range_succ, add_sub_cancel_left]
  have hR0 :
      adamsStateMatrixR (d := 0) (fun _ ↦ (1 : R)) (fun _ ↦ (1 / 2 : R)) (1 / 2 : R)
          (2 * halfH) fx r 0 =
        1 + (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx) := by
    rw [adamsStateMatrixR_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), hhb, one_smul]
    have hpow_add : heunPolyMatrix halfH fx r + (halfH • fx) ^ (r + 1) =
        heunPolyMatrix halfH fx (r + 1) := by
      rw [← hpoly_diff, add_sub_cancel]
    have hleft_smul : (2 * halfH) • (((1 / 2 : R) • heunPolyMatrix halfH fx r +
        (halfH • fx) ^ (r + 1)) * fx) =
        halfH • (heunPolyMatrix halfH fx r * fx) +
          (2 * halfH) • ((halfH • fx) ^ (r + 1) * fx) := by
      rw [Matrix.add_mul, smul_add, Matrix.smul_mul, smul_smul]
      congr 2
    have hright_smul : (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fx) =
        (2 * halfH) • (heunPolyMatrix halfH fx r * fx) +
          (2 * halfH) • ((halfH • fx) ^ (r + 1) * fx) := by
      rw [← hpow_add, Matrix.add_mul, smul_add]
    have hsplit_Cr : (2 * halfH) • (heunPolyMatrix halfH fx r * fx) =
        halfH • (heunPolyMatrix halfH fx r * fx) +
          halfH • (heunPolyMatrix halfH fx r * fx) := by
      rw [← add_smul]
      congr 1
      ring
    rw [hleft_smul, hpow_add, hright_smul, hsplit_Cr, heunPolyMatrix_succ_right halfH fx r]
    abel
  have hQ0 :
      adamsAlgMatrixQ (d := 0) (fun _ ↦ (1 : R)) (fun _ ↦ (1 / 2 : R)) (1 / 2 : R)
          (2 * halfH) fx fy r false 0 =
        (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy) -
          halfH • (heunPolyMatrix halfH fx r * fy) := by
    rw [adamsAlgMatrixQ_def, hhb, one_smul]
    simp only [Bool.false_and, Bool.false_eq_true, ite_false, add_zero]
    have hpow_add : heunPolyMatrix halfH fx r + (halfH • fx) ^ (r + 1) =
        heunPolyMatrix halfH fx (r + 1) := by
      rw [← hpoly_diff, add_sub_cancel]
    have hleft_smul : (2 * halfH) • (((1 / 2 : R) • heunPolyMatrix halfH fx r +
        (halfH • fx) ^ (r + 1)) * fy) =
        halfH • (heunPolyMatrix halfH fx r * fy) +
          (2 * halfH) • ((halfH • fx) ^ (r + 1) * fy) := by
      rw [Matrix.add_mul, smul_add, Matrix.smul_mul, smul_smul]
      congr 2
    have hright_smul : (2 * halfH) • (heunPolyMatrix halfH fx (r + 1) * fy) =
        (2 * halfH) • (heunPolyMatrix halfH fx r * fy) +
          (2 * halfH) • ((halfH • fx) ^ (r + 1) * fy) := by
      rw [← hpow_add, Matrix.add_mul, smul_add]
    have hsplit_Cr : (2 * halfH) • (heunPolyMatrix halfH fx r * fy) =
        halfH • (heunPolyMatrix halfH fx r * fy) +
          halfH • (heunPolyMatrix halfH fx r * fy) := by
      rw [← add_smul]
      congr 1
      ring
    rw [hleft_smul, hright_smul, hsplit_Cr]
    abel
  rw [adamsPerfectLeadMatrixK_def, adamsHistoryBlockH_def, heunPerfectSparsePencil_def, hhb,
    hR0, hQ0]

/-- Counterexample refuting the paper's claim (`psastab.tex:1044, 1697`) that the Appendix B
matrix $K = \begin{bmatrix} I & 0 \\ g_x & g_y \end{bmatrix}$ governs both extrapolation and
perfect interfacing: on the 2-state, 1-algebraic-variable DAE witness `twoStateOneAlg` at
$k = 1$, $r = 1$, $h = 1/10$, zero prior history $(\tilde{x}_n, \tilde{y}_n) = (0, 0)$, and
$\tilde{y}_{n+1} = 1$, we have $\tilde{x}_{n+1} = (0, 1/20) \neq 0$, whereas solving
$K \mathbf{z}_{n+1} = H_1 \mathbf{z}_n = 0$ would force $\tilde{x}_{n+1} = 0$. -/
theorem adamsExtrapLeadMatrixK_counterexample_perfect_interfacing :
    let dxNext : Fin 2 → ℂ :=
      linAdamsIterate (d := 0) (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 / 2 : ℂ)) (1 / 2 : ℂ)
        (1 / 10 : ℂ) twoStateOneAlgFx twoStateOneAlgFy (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) 1
    dxNext ≠ 0 ∧
      (∀ dyNext : Fin 1 → ℂ,
        adamsExtrapLeadMatrixK twoStateOneAlgGx twoStateOneAlgGy *ᵥ
          Sum.elim dxNext dyNext ≠ 0) := by
  intro dxNext
  have hval : dxNext = ![0, (1 / 20 : ℂ)] := by
    simp only [dxNext, linAdamsIterate_succ, linAdamsIterate_zero, linAdamsCorrectorStep_def,
      linAdamsPredictor_def]
    rw [twoStateOneAlgFx_def, twoStateOneAlgFy_def]
    ext i
    fin_cases i
    · simp [dotProduct]
    · simp [dotProduct]
      norm_num
  refine ⟨?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 1
    rw [hval] at h1
    simp at h1
  · intro dyNext hK0
    have htop := congrFun hK0 (Sum.inl 1)
    rw [adamsExtrapLeadMatrixK_def, Matrix.fromBlocks_mulVec] at htop
    simp only [Function.comp_def, Sum.elim_inl, Matrix.one_mulVec, Matrix.zero_mulVec,
      add_zero] at htop
    rw [hval] at htop
    simp at htop

end Papers.arxiv_2304_05955
