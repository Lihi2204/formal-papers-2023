module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Periodic discrete Darboux transforms", arXiv:2307.02649 (arXiv:2307.02649v1),
   https://arxiv.org/abs/2307.02649v1, DOI: https://doi.org/10.1016/j.difgeo.2023.102065.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2307_02649.DiscreteDarboux

/-!
# Discrete Monodromy and Linear Recurrence of the Discrete Polarised Circle

Discrete monodromy operators, the discrete monodromy eigenvector criterion for periodic Darboux
transforms, three-vertex second-order linear recurrence elimination and reconstruction for
$\mathcal{D}^\mu$-parallel lifts, and mode solutions for the discrete polarised circle under
standard Lean axioms (`arXiv:2307.02649v1`, §3.3, lines 1109–1185, 1199–1203).

## Main declarations

- `discMonodromyMap`, `discMonodromyEquiv`, `discMonodromyEquiv_smul_parallel`,
  `discMonodromy_periodic_tfae`.
- `IsDiscSecondOrderRec`, `discCalDParallelInt_iff_secondOrderRec`,
  `discDiff_b_eq_of_isDiscCalDParallelInt`.
- `discCircleRoot`, `discCircleWeight`, `discJkCircle`, `discJkCircle_secondOrderRec_iff`,
  `discCircleBase0`, `discCircleBase1`, `discCircleA0`, `discCircleA1`, `discCircleA`,
  `discCircleB`, `isDiscCalDParallelInt_discCircleA_discCircleB`,
  `discCircleA0_period_eq_discCircleA1_period`.

## Source correspondence

Corresponds to `discreteDarboux.tex` (`arXiv:2307.02649v1`), §3.3:
`\label{subsect:discMon}`, and `\label{eqn:diffPar2}`
(lines 1109–1185, 1199–1203).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2307_02649
open Complex MulOpposite Set
open Quaternion (quatI quatJ quatK norm_quatJ)
open SimpleGraph (intLineGraph)
open scoped LinearAlgebra.Projectivization Quaternion Real RightActions

/-! ### 1. Discrete monodromy and periodic parallel sections -/

/-- Discrete monodromy operator $\mathcal{M}_{r,\mu}(n_0, M) =
\prod_{\kappa=n_0}^{n_0+M-1} \mathrm{d}^\mu_{\kappa+1,\kappa}$ over $M$ steps from $n_0$. -/
def discMonodromyMap (m : ℤ → ℤ → ℝ) (μ : ℝ) (x : ℤ → ℍ[ℝ]) (n₀ : ℤ) :
    ℕ → ((Fin 2 → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]))
  | 0 => LinearMap.id
  | k + 1 => (discConnMap m μ x (n₀ + k + 1) (n₀ + k)).comp (discMonodromyMap m μ x n₀ k)
@[simp, grind =] theorem discMonodromyMap_zero (m : ℤ → ℤ → ℝ) (μ : ℝ) (x : ℤ → ℍ[ℝ]) (n₀ : ℤ) :
    discMonodromyMap m μ x n₀ 0 = LinearMap.id := by rfl
@[simp, grind =] theorem discMonodromyMap_succ (m : ℤ → ℤ → ℝ) (μ : ℝ) (x : ℤ → ℍ[ℝ])
    (n₀ : ℤ) (k : ℕ) : discMonodromyMap m μ x n₀ (k + 1) =
      (discConnMap m μ x (n₀ + k + 1) (n₀ + k)).comp (discMonodromyMap m μ x n₀ k) := by rfl

/-- Invertible discrete monodromy automorphism on $\mathbb{H}^2$ along $M$ forward steps. -/
def discMonodromyEquiv {m : ℤ → ℤ → ℝ} {μ : ℝ} {x : ℤ → ℍ[ℝ]}
    (hx : IsDiscretePolarisedCurve intLineGraph m x)
    (hnondeg : ∀ i j, intLineGraph.Adj i j → μ ≠ m i j) (n₀ : ℤ) :
    ℕ → ((Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]))
  | 0 => LinearEquiv.refl ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])
  | k + 1 => (discMonodromyEquiv hx hnondeg n₀ k).trans (discConnEquiv
      (hx.symm_weight (intLineGraph_adj_succ (n₀ + k)))
      (hx.weight_ne_zero (intLineGraph_adj_succ (n₀ + k)))
      (hx.ne_of_adj (intLineGraph_adj_succ (n₀ + k)))
      (hnondeg (n₀ + k) (n₀ + k + 1) (intLineGraph_adj_succ (n₀ + k))))
@[simp] theorem discMonodromyEquiv_toLinearMap {m : ℤ → ℤ → ℝ} {μ : ℝ} {x : ℤ → ℍ[ℝ]}
    (hx : IsDiscretePolarisedCurve intLineGraph m x)
    (hnondeg : ∀ i j, intLineGraph.Adj i j → μ ≠ m i j) (n₀ : ℤ) (M : ℕ) :
    (discMonodromyEquiv hx hnondeg n₀ M).toLinearMap = discMonodromyMap m μ x n₀ M := by
  induction M with
  | zero => rfl
  | succ k ih =>
    exact LinearMap.ext fun v ↦ by simp [discMonodromyEquiv, ← LinearMap.congr_fun ih v]
@[simp, grind =] theorem discMonodromyEquiv_apply {m : ℤ → ℤ → ℝ} {μ : ℝ} {x : ℤ → ℍ[ℝ]}
    (hx : IsDiscretePolarisedCurve intLineGraph m x)
    (hnondeg : ∀ i j, intLineGraph.Adj i j → μ ≠ m i j) (n₀ : ℤ) (M : ℕ) (v : Fin 2 → ℍ[ℝ]) :
    discMonodromyEquiv hx hnondeg n₀ M v = discMonodromyMap m μ x n₀ M v :=
  LinearMap.congr_fun (discMonodromyEquiv_toLinearMap hx hnondeg n₀ M) v

/-- Parallel transport product law: a $(\mathrm{d}^\mu)^P$-parallel section $L$ satisfies
$\mathcal{M}_{r,\mu}(n_0, M) \cdot L_{n_0} = L_{n_0 + M}$. -/
theorem discMonodromyEquiv_smul_parallel {m : ℤ → ℤ → ℝ} {μ : ℝ} {x : ℤ → ℍ[ℝ]}
    (hx : IsDiscretePolarisedCurve intLineGraph m x)
    (hnondeg : ∀ i j, intLineGraph.Adj i j → μ ≠ m i j) {L : ℤ → QuatProjLine}
    (hpar : IsDiscFlatConnParallel intLineGraph m μ x hx hnondeg L) (n₀ : ℤ) (M : ℕ) :
    discMonodromyEquiv hx hnondeg n₀ M • L n₀ = L (n₀ + M) := by
  induction M with
  | zero =>
    rw [show discMonodromyEquiv hx hnondeg n₀ 0 = 1 from rfl, one_smul, Nat.cast_zero, add_zero]
  | succ k ih =>
    have hstep := isDiscFlatConnParallel_iff.1 hpar (n₀ + k) (n₀ + k + 1)
      (intLineGraph_adj_succ (n₀ + k))
    rw [discFlatConn_apply] at hstep
    calc discMonodromyEquiv hx hnondeg n₀ (k + 1) • L n₀
        = discConnEquiv (hx.symm_weight (intLineGraph_adj_succ (n₀ + k)))
            (hx.weight_ne_zero (intLineGraph_adj_succ (n₀ + k)))
            (hx.ne_of_adj (intLineGraph_adj_succ (n₀ + k)))
            (hnondeg (n₀ + k) (n₀ + k + 1) (intLineGraph_adj_succ (n₀ + k))) •
              (discMonodromyEquiv hx hnondeg n₀ k • L n₀) := by rw [← mul_smul]; rfl
      _ = L (n₀ + (k + 1 : ℕ)) := by rw [ih, hstep]; push_cast; ring_nf

private lemma discConnEquiv_period_eq {m : ℤ → ℤ → ℝ} {μ : ℝ} {x : ℤ → ℍ[ℝ]} {M : ℤ}
    (hx_per : Function.Periodic x M) (hm_per : ∀ i j, m (i + M) (j + M) = m i j)
    (hx : IsDiscretePolarisedCurve intLineGraph m x)
    (hnondeg : ∀ i j, intLineGraph.Adj i j → μ ≠ m i j)
    {i j : ℤ} (hadj : intLineGraph.Adj i j) (hadjM : intLineGraph.Adj (i + M) (j + M)) :
    discConnEquiv (hx.symm_weight hadjM) (hx.weight_ne_zero hadjM) (hx.ne_of_adj hadjM)
      (hnondeg (i + M) (j + M) hadjM) =
    discConnEquiv (hx.symm_weight hadj) (hx.weight_ne_zero hadj) (hx.ne_of_adj hadj)
      (hnondeg i j hadj) := LinearEquiv.ext fun v ↦ by
  have hd : discDualForm m x (i + M) (j + M) = discDualForm m x i j := by
    simp only [discDualForm_def, discDiff_apply, hm_per i j, hx_per i, hx_per j]
  simp [discConnEquiv_apply, discConnMap_apply, discEta_def, hx_per i, hx_per j, hd]

/-- Discrete monodromy eigenvector characterization of $M$-periodic Darboux transforms: for an
$M$-periodic polarised curve $(x, m)$ and a $(\mathrm{d}^\mu)^P$-parallel section
$L_n = \psi(\hat{x}_n)\mathbb{H}$, $\hat{x}$ is $M$-periodic iff $L_{n_0 + M} = L_{n_0}$ iff
$\psi(\hat{x}_{n_0})$ is a right-$\mathbb{H}$-eigenvector of $\mathcal{M}_{r,\mu}(n_0, M)$. -/
theorem discMonodromy_periodic_tfae {m : ℤ → ℤ → ℝ} {μ : ℝ} {x xHat : ℤ → ℍ[ℝ]}
    (hx : IsDiscretePolarisedCurve intLineGraph m x)
    (hnondeg : ∀ i j, intLineGraph.Adj i j → μ ≠ m i j) (M : ℕ)
    (hx_per : Function.Periodic x (M : ℤ)) (hm_per : ∀ i j, m (i + M) (j + M) = m i j)
    (hpar : IsDiscFlatConnParallel intLineGraph m μ x hx hnondeg (fun n ↦ affineChartPt (xHat n)))
    (n₀ : ℤ) :
    List.TFAE [Function.Periodic xHat (M : ℤ),
      affineChartPt (xHat (n₀ + M)) = affineChartPt (xHat n₀),
      ∃ h : ℍ[ℝ], h ≠ 0 ∧
        discMonodromyMap m μ x n₀ M (affineLift (xHat n₀)) = affineLift (xHat n₀) <• h] := by
  set L : ℤ → QuatProjLine := fun n ↦ affineChartPt (xHat n)
  have h23 : L (n₀ + M) = L n₀ → ∃ h : ℍ[ℝ], h ≠ 0 ∧
      discMonodromyMap m μ x n₀ M (affineLift (xHat n₀)) = affineLift (xHat n₀) <• h := fun hL ↦ by
    have hact := (discMonodromyEquiv_smul_parallel hx hnondeg hpar n₀ M).trans hL
    dsimp only [L] at hact
    rw [affineChartPt_def, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at hact
    rcases hact with ⟨u, hu⟩
    refine ⟨(u : ℍ[ℝ]ᵐᵒᵖ).unop, (MulOpposite.unop_ne_zero_iff _).2 u.ne_zero, ?_⟩
    rw [Units.smul_def, LinearEquiv.smul_def, discMonodromyEquiv_apply,
      ← op_unop (u : ℍ[ℝ]ᵐᵒᵖ)] at hu; exact hu.symm
  have h32 : (∃ h : ℍ[ℝ], h ≠ 0 ∧
      discMonodromyMap m μ x n₀ M (affineLift (xHat n₀)) = affineLift (xHat n₀) <• h) →
      L (n₀ + M) = L n₀ := fun ⟨h, _, heig⟩ ↦ by
    rw [← discMonodromyEquiv_smul_parallel hx hnondeg hpar n₀ M]; dsimp only [L]
    rw [affineChartPt_def, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨op h, by simpa [LinearEquiv.smul_def] using heig.symm⟩
  have h21 : L (n₀ + M) = L n₀ → Function.Periodic xHat (M : ℤ) := fun hL₀ n ↦ by
    suffices hLn : ∀ k : ℤ, L (k + M) = L k from affineChartPt_inj.1 (hLn n)
    intro k
    induction (intLineGraph.reachable_iff_reflTransGen n₀ k).1 (intLineGraph_connected n₀ k) with
    | refl => exact hL₀
    | @tail a b _ hadj ih =>
      have hadjM : intLineGraph.Adj (a + M) (b + M) := (intLineGraph_adj_iff (a + M) (b + M)).2 <|
        ((intLineGraph_adj_iff a b).1 hadj).imp (fun h ↦ by omega) (fun h ↦ by omega)
      rw [← isDiscFlatConnParallel_iff.1 hpar a b hadj,
        ← isDiscFlatConnParallel_iff.1 hpar (a + M) (b + M) hadjM, discFlatConn_apply,
        discFlatConn_apply, ih, discConnEquiv_period_eq hx_per hm_per hx hnondeg hadj hadjM]
  tfae_have 1 → 2 := fun hp ↦ congrArg affineChartPt (hp n₀)
  tfae_have 2 → 3 := h23; tfae_have 3 → 2 := h32; tfae_have 2 → 1 := h21; tfae_finish

/-! ### 2. Three-vertex second-order recurrence elimination and reconstruction -/

/-- Three-vertex second-order linear recurrence for $a$:
$\mu\,\mathrm{d}x^d_{n,n+1} a_n - (\mathrm{d}x_{n,n+1})^{-1} \mathrm{d}a_{n,n+1} +
(\mathrm{d}x_{n+1,n+2})^{-1} \mathrm{d}a_{n+1,n+2} = 0$. -/
def IsDiscSecondOrderRec (m : ℤ → ℤ → ℝ) (μ : ℝ) (x a : ℤ → ℍ[ℝ]) : Prop :=
  ∀ n : ℤ, μ • (discDualForm m x n (n + 1) * a n) -
    (discDiff x n (n + 1))⁻¹ * discDiff a n (n + 1) +
    (discDiff x (n + 1) (n + 2))⁻¹ * discDiff a (n + 1) (n + 2) = 0
theorem isDiscSecondOrderRec_def (m : ℤ → ℤ → ℝ) (μ : ℝ) (x a : ℤ → ℍ[ℝ]) :
    IsDiscSecondOrderRec m μ x a = ∀ n : ℤ, μ • (discDualForm m x n (n + 1) * a n) -
      (discDiff x n (n + 1))⁻¹ * discDiff a n (n + 1) +
      (discDiff x (n + 1) (n + 2))⁻¹ * discDiff a (n + 1) (n + 2) = 0 := by rfl
@[simp, grind =] theorem isDiscSecondOrderRec_iff {m : ℤ → ℤ → ℝ} {μ : ℝ} {x a : ℤ → ℍ[ℝ]} :
    IsDiscSecondOrderRec m μ x a ↔ ∀ n : ℤ, μ • (discDualForm m x n (n + 1) * a n) -
      (discDiff x n (n + 1))⁻¹ * discDiff a n (n + 1) +
      (discDiff x (n + 1) (n + 2))⁻¹ * discDiff a (n + 1) (n + 2) = 0 := by rfl

/-- Elimination of $b$ and converse reconstruction between `IsDiscCalDParallelInt` and
`IsDiscSecondOrderRec` along a polarised curve $x$ on $\mathbb{Z}$. -/
theorem discCalDParallelInt_iff_secondOrderRec {m : ℤ → ℤ → ℝ} {μ : ℝ} {x a b : ℤ → ℍ[ℝ]}
    (hx : IsDiscretePolarisedCurve intLineGraph m x) :
    IsDiscCalDParallelInt m μ x a b ↔
      (∀ n : ℤ, b n = -(discDiff x n (n + 1))⁻¹ * discDiff a n (n + 1)) ∧
        IsDiscSecondOrderRec m μ x a := by
  have hdx_ne (n : ℤ) : discDiff x n (n + 1) ≠ 0 := by
    rw [discDiff_apply]; exact sub_ne_zero.2 (hx.ne_of_adj (intLineGraph_adj_succ n))
  constructor
  · intro hpar
    have hb (n : ℤ) : b n = -(discDiff x n (n + 1))⁻¹ * discDiff a n (n + 1) := by
      rw [(isDiscCalDParallelInt_iff.1 hpar n).1, neg_mul, mul_neg, neg_neg, ← mul_assoc,
        inv_mul_cancel₀ (hdx_ne n), one_mul]
    refine ⟨hb, isDiscSecondOrderRec_iff.2 fun n ↦ ?_⟩
    have hdb := (isDiscCalDParallelInt_iff.1 hpar n).2
    rw [discDiff_apply, hb n, hb (n + 1), show (n + 1) + 1 = n + 2 by ring, neg_mul, neg_mul,
      sub_neg_eq_add] at hdb
    calc μ • (discDualForm m x n (n + 1) * a n) -
          (discDiff x n (n + 1))⁻¹ * discDiff a n (n + 1) +
          (discDiff x (n + 1) (n + 2))⁻¹ * discDiff a (n + 1) (n + 2)
        = μ • (discDualForm m x n (n + 1) * a n) +
            (-((discDiff x n (n + 1))⁻¹ * discDiff a n (n + 1)) +
              (discDiff x (n + 1) (n + 2))⁻¹ * discDiff a (n + 1) (n + 2)) := by abel
      _ = 0 := by rw [hdb, add_neg_cancel]
  · rintro ⟨hb, hrec⟩
    refine isDiscCalDParallelInt_iff.2 fun n ↦ ⟨?_, ?_⟩
    · rw [hb n, neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (hdx_ne n), one_mul, neg_neg]
    · have hr := isDiscSecondOrderRec_iff.1 hrec n
      rw [discDiff_apply, hb n, hb (n + 1), show (n + 1) + 1 = n + 2 by ring]
      refine eq_neg_of_add_eq_zero_right ?_
      rw [neg_mul, neg_mul, sub_neg_eq_add, ← hr]; abel

/-- Difference identity $\mathrm{d}b_{n,n+1} = -(\mathrm{d}x_{n,n+1})^{-1}\mathrm{d}a_{n,n+1} +
(\mathrm{d}x_{n+1,n+2})^{-1}\mathrm{d}a_{n+1,n+2}$. -/
theorem discDiff_b_eq_of_isDiscCalDParallelInt {m : ℤ → ℤ → ℝ} {μ : ℝ} {x a b : ℤ → ℍ[ℝ]}
    (hx : IsDiscretePolarisedCurve intLineGraph m x) (hpar : IsDiscCalDParallelInt m μ x a b)
    (n : ℤ) : discDiff b n (n + 1) = -(discDiff x n (n + 1))⁻¹ * discDiff a n (n + 1) +
      (discDiff x (n + 1) (n + 2))⁻¹ * discDiff a (n + 1) (n + 2) := by
  have hb := ((discCalDParallelInt_iff_secondOrderRec hx).1 hpar).1
  rw [discDiff_apply, hb n, hb (n + 1), show (n + 1) + 1 = n + 2 by ring, neg_mul, neg_mul,
    sub_neg_eq_add]

/-! ### 3. Discrete polarised circle, closed-form transforms, and resonance -/

/-- Primitive $M$-th root of unity $\omega_M = e^{2\pi i / M} \in \mathbb{C}$. -/
def discCircleRoot (M : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
theorem discCircleRoot_def (M : ℕ) :
    discCircleRoot M = Complex.exp (2 * Real.pi * Complex.I / M) := by rfl
/-- Constant polarisation weight $m = |1 - e^{2\pi i / M}|^{-2}$ of the discrete circle. -/
def discCircleWeight (M : ℕ) : ℝ := (‖1 - discCircleRoot M‖ ^ 2)⁻¹
theorem discCircleWeight_def (M : ℕ) :
    discCircleWeight M = (‖1 - discCircleRoot M‖ ^ 2)⁻¹ := by rfl
/-- Discrete circle $x_n = \mathbf{j}\,e^{2\pi i n / M}$ in the $\mathbf{j}\mathbf{k}$-plane. -/
def discJkCircle (M : ℕ) (n : ℤ) : ℍ[ℝ] := quatJ * complexToQuat (discCircleRoot M ^ n)
theorem discJkCircle_def (M : ℕ) (n : ℤ) :
    discJkCircle M n = quatJ * complexToQuat (discCircleRoot M ^ n) := by rfl

@[simp] theorem norm_discCircleRoot (M : ℕ) : ‖discCircleRoot M‖ = 1 := by
  rw [discCircleRoot_def, show 2 * (Real.pi : ℂ) * Complex.I / M =
    ((2 * Real.pi / M : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- `discCircleRoot M` is nonzero for every $M$. -/
theorem discCircleRoot_ne_zero (M : ℕ) : discCircleRoot M ≠ 0 := Complex.exp_ne_zero _
/-- Complex conjugation inverts `discCircleRoot M`. -/
theorem star_discCircleRoot (M : ℕ) : star (discCircleRoot M) = (discCircleRoot M)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj', norm_discCircleRoot]; simp

/-- For $M \ge 2$, `discCircleRoot M` is distinct from $1$. -/
theorem discCircleRoot_ne_one {M : ℕ} (hM : 2 ≤ M) : discCircleRoot M ≠ 1 := fun h1 ↦ by
  rcases Complex.exp_eq_one_iff.1 h1 with ⟨k, hk⟩
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  have hkM : (1 : ℂ) = k * M := mul_right_cancel₀ hpi <| by
    calc 1 * (2 * (Real.pi : ℂ) * Complex.I)
        = (2 * Real.pi * Complex.I / M) * M := by rw [one_mul, div_mul_cancel₀ _ hM0]
      _ = (k * M) * (2 * Real.pi * Complex.I) := by rw [hk]; ring
  have hkM_int : (1 : ℤ) = k * (M : ℤ) := by exact_mod_cast hkM
  have : (M : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨k, by linarith⟩
  omega

/-- For $M \ge 1$, the $M$-th power of `discCircleRoot M` is $1$. -/
theorem discCircleRoot_zpow_period {M : ℕ} (hM : 1 ≤ M) : discCircleRoot M ^ (M : ℤ) = 1 := by
  rw [zpow_natCast, discCircleRoot_def, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
  exact Complex.exp_two_pi_mul_I

/-- Squared chord length identity $(1 - \omega)(1 - \omega^{-1}) = |1 - \omega|^2 = m^{-1}$. -/
theorem one_sub_root_mul_one_sub_inv (M : ℕ) :
    (1 - discCircleRoot M) * (1 - (discCircleRoot M)⁻¹) =
      ((‖1 - discCircleRoot M‖ ^ 2 : ℝ) : ℂ) := by
  calc (1 - discCircleRoot M) * (1 - (discCircleRoot M)⁻¹)
      = (1 - discCircleRoot M) * star (1 - discCircleRoot M) := by
          rw [star_sub, star_one, star_discCircleRoot]
    _ = ((‖1 - discCircleRoot M‖ ^ 2 : ℝ) : ℂ) := by
          rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For $M \ge 2$, the discrete circle weight `discCircleWeight M` is strictly positive. -/
theorem discCircleWeight_pos {M : ℕ} (hM : 2 ≤ M) : 0 < discCircleWeight M :=
  inv_pos.2 (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (discCircleRoot_ne_one hM).symm)))

private lemma quatJ_mul_complexToQuat_mem_jkPlane (z : ℂ) : quatJ * complexToQuat z ∈ jkPlane := by
  rw [← quatOfComplexPair_zero_left z, mem_jkPlane_iff]; simp

/-- Every point of `discJkCircle M` lies on the unit circle in `jkPlane`. -/
theorem discJkCircle_mem_jkPlane_and_norm (M : ℕ) (n : ℤ) :
    discJkCircle M n ∈ jkPlane ∧ ‖discJkCircle M n‖ = 1 := by
  refine ⟨quatJ_mul_complexToQuat_mem_jkPlane _, ?_⟩
  rw [discJkCircle_def, norm_mul, norm_quatJ, one_mul, norm_complexToQuat, norm_zpow,
    norm_discCircleRoot, one_zpow]

/-- `discJkCircle M` is $M$-periodic. -/
theorem discJkCircle_periodic (M : ℕ) : Function.Periodic (discJkCircle M) (M : ℤ) := fun n ↦ by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · rw [discJkCircle_def, discJkCircle_def, zpow_add₀ (discCircleRoot_ne_zero M),
      discCircleRoot_zpow_period (Nat.pos_of_ne_zero hM), mul_one]

/-- For $M \ge 2$, `discJkCircle M` with constant weight `discCircleWeight M` is polarised. -/
theorem isDiscretePolarisedCurve_discJkCircle {M : ℕ} (hM : 2 ≤ M) :
    IsDiscretePolarisedCurve intLineGraph (fun _ _ ↦ discCircleWeight M) (discJkCircle M) := by
  refine isDiscretePolarisedCurve_iff.2 ⟨fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ (discCircleWeight_pos hM).ne', fun i j hadj heq ↦ ?_⟩
  have hz : discCircleRoot M ^ i = discCircleRoot M ^ j := by
    have h1 := congrArg (quatOfComplexPair 0 1 * ·) heq
    rw [discJkCircle_def, discJkCircle_def, ← quatOfComplexPair_zero_left,
      ← quatOfComplexPair_zero_left, quatOfComplexPair_mul, quatOfComplexPair_mul,
      quatOfComplexPair_inj] at h1
    simpa using h1.1
  rcases (intLineGraph_adj_iff i j).1 hadj with rfl | rfl <;>
    rw [zpow_add_one₀ (discCircleRoot_ne_zero M)] at hz
  · exact discCircleRoot_ne_one hM (mul_left_cancel₀ (zpow_ne_zero i (discCircleRoot_ne_zero M))
      (hz.symm.trans (mul_one _).symm))
  · exact discCircleRoot_ne_one hM (mul_left_cancel₀ (zpow_ne_zero j (discCircleRoot_ne_zero M))
      (hz.trans (mul_one _).symm))

private lemma inv_discDiff_discJkCircle_succ (M : ℕ) (n : ℤ) :
    (discDiff (discJkCircle M) n (n + 1))⁻¹ = -(discCircleWeight M) •
      (quatJ * complexToQuat (discCircleRoot M ^ n * (1 - discCircleRoot M))) := by
  have hdiff : discDiff (discJkCircle M) n (n + 1) =
      quatJ * complexToQuat (discCircleRoot M ^ n * (1 - discCircleRoot M)) := by
    rw [discDiff_apply, discJkCircle_def, discJkCircle_def,
      zpow_add_one₀ (discCircleRoot_ne_zero M), ← mul_sub, ← map_sub]; congr 2; ring
  have hnorm : (‖discDiff (discJkCircle M) n (n + 1)‖ ^ 2)⁻¹ = discCircleWeight M := by
    rw [hdiff, norm_mul, norm_quatJ, one_mul, norm_complexToQuat, norm_mul, norm_zpow,
      norm_discCircleRoot, one_zpow, one_mul]; rfl
  rw [inv_eq_norm_sq_inv_smul_star, hnorm, hdiff,
    star_eq_neg_of_mem_pureQuat (jkPlane_le_pureQuat (quatJ_mul_complexToQuat_mem_jkPlane _)),
    smul_neg, neg_smul]

/-- Explicit second-order linear recurrence for `discJkCircle M`:
$\omega_M a_{n+2} - (1 + \omega_M) a_{n+1} + (1 - \mu |1 - \omega_M|^2) a_n = 0$. -/
theorem discJkCircle_secondOrderRec_iff {M : ℕ} (hM : 2 ≤ M) (μ : ℝ) (a : ℤ → ℍ[ℝ]) :
    IsDiscSecondOrderRec (fun _ _ ↦ discCircleWeight M) μ (discJkCircle M) a ↔
      ∀ n : ℤ, complexToQuat (discCircleRoot M) * a (n + 2) -
        complexToQuat (1 + discCircleRoot M) * a (n + 1) +
        ((1 - μ * ‖1 - discCircleRoot M‖ ^ 2 : ℝ) : ℍ[ℝ]) * a n = 0 := by
  set ω := discCircleRoot M; set m := discCircleWeight M
  have hω_ne : ω ≠ 0 := discCircleRoot_ne_zero M
  have hnorm_inv : m⁻¹ = ‖1 - ω‖ ^ 2 := inv_inv _
  refine isDiscSecondOrderRec_iff.trans <| forall_congr' fun n ↦ ?_
  set P : ℍ[ℝ] := m • (quatJ * complexToQuat (ω ^ n * (1 - ω)))
  have hP_ne : P ≠ 0 := smul_ne_zero (discCircleWeight_pos hM).ne' (mul_ne_zero quatJ_ne_zero
    ((map_ne_zero _).2 (mul_ne_zero (zpow_ne_zero n hω_ne)
      (sub_ne_zero.2 (discCircleRoot_ne_one hM).symm))))
  have hinv0 : (discDiff (discJkCircle M) n (n + 1))⁻¹ = -P := by
    simpa [P, ω, m, neg_smul] using inv_discDiff_discJkCircle_succ M n
  have hinv1 : (discDiff (discJkCircle M) (n + 1) (n + 2))⁻¹ = -P * complexToQuat ω := by
    have h := inv_discDiff_discJkCircle_succ M (n + 1)
    rw [show (n + 1) + 1 = n + 2 by ring] at h; rw [h]; dsimp only [P, ω, m]
    rw [zpow_add_one₀ hω_ne, show ω ^ n * ω * (1 - ω) = ω ^ n * (1 - ω) * ω by ring, map_mul,
      ← mul_assoc quatJ, ← Algebra.smul_mul_assoc, neg_smul, neg_mul]
  have hkey : μ • (discDualForm (fun _ _ ↦ m) (discJkCircle M) n (n + 1) * a n) -
      (discDiff (discJkCircle M) n (n + 1))⁻¹ * discDiff a n (n + 1) +
      (discDiff (discJkCircle M) (n + 1) (n + 2))⁻¹ * discDiff a (n + 1) (n + 2) =
      P * (complexToQuat ω * a (n + 2) - complexToQuat (1 + ω) * a (n + 1) +
        ((1 - μ * ‖1 - ω‖ ^ 2 : ℝ) : ℍ[ℝ]) * a n) := by
    rw [discDualForm_def, hinv0, smul_neg, hinv1, discDiff_apply a n (n + 1),
      discDiff_apply a (n + 1) (n + 2), map_add, map_one, ← hnorm_inv, Quaternion.coe_sub,
      Quaternion.coe_one, sub_mul, one_mul, Quaternion.coe_mul_eq_smul]
    simp only [neg_mul, mul_add, mul_sub, add_mul, one_mul, smul_mul_assoc, mul_smul_comm,
      smul_neg, smul_smul, mul_assoc]; module
  rw [hkey, mul_eq_zero]; simp [hP_ne]

/-- First complex mode base $\alpha_0(M, s) = \frac{1}{2}(\omega^{-1}(1 - s) + (1 + s))$. -/
def discCircleBase0 (M : ℕ) (s : ℂ) : ℂ := 2⁻¹ * ((discCircleRoot M)⁻¹ * (1 - s) + (1 + s))
theorem discCircleBase0_def (M : ℕ) (s : ℂ) :
    discCircleBase0 M s = 2⁻¹ * ((discCircleRoot M)⁻¹ * (1 - s) + (1 + s)) := by rfl
/-- Second complex mode base $\alpha_1(M, s) = \frac{1}{2}(\omega(1 + s) + (1 - s))$. -/
def discCircleBase1 (M : ℕ) (s : ℂ) : ℂ := 2⁻¹ * (discCircleRoot M * (1 + s) + (1 - s))
theorem discCircleBase1_def (M : ℕ) (s : ℂ) :
    discCircleBase1 M s = 2⁻¹ * (discCircleRoot M * (1 + s) + (1 - s)) := by rfl
/-- Mode sequence $a_{0,n}^\pm = (\alpha_0(M, \pm s))^n$. -/
def discCircleA0 (M : ℕ) (s : ℂ) (n : ℤ) : ℂ := discCircleBase0 M s ^ n
/-- Mode sequence $a_{1,n}^\pm = (\alpha_1(M, \pm s))^n$. -/
def discCircleA1 (M : ℕ) (s : ℂ) (n : ℤ) : ℂ := discCircleBase1 M s ^ n
theorem discCircleA0_def (M : ℕ) (s : ℂ) (n : ℤ) :
    discCircleA0 M s n = discCircleBase0 M s ^ n := by rfl
theorem discCircleA1_def (M : ℕ) (s : ℂ) (n : ℤ) :
    discCircleA1 M s n = discCircleBase1 M s ^ n := by rfl

/-- General quaternion solution $a_n = (c_0^- a_{0,n}^- + c_0^+ a_{0,n}^+) +
\mathbf{j}(c_1^- a_{1,n}^- + c_1^+ a_{1,n}^+)$ for the discrete circle. -/
def discCircleA (M : ℕ) (s c₀m c₀p c₁m c₁p : ℂ) (n : ℤ) : ℍ[ℝ] :=
  quatOfComplexPair (c₀m * discCircleA0 M (-s) n + c₀p * discCircleA0 M s n)
    (c₁m * discCircleA1 M (-s) n + c₁p * discCircleA1 M s n)
theorem discCircleA_def (M : ℕ) (s c₀m c₀p c₁m c₁p : ℂ) (n : ℤ) :
    discCircleA M s c₀m c₀p c₁m c₁p n =
      quatOfComplexPair (c₀m * discCircleA0 M (-s) n + c₀p * discCircleA0 M s n)
        (c₁m * discCircleA1 M (-s) n + c₁p * discCircleA1 M s n) := by rfl

/-- Companion quaternion sequence $b_n = b_{0,n} + \mathbf{j} b_{1,n}$ for `discCircleA`. -/
def discCircleB (M : ℕ) (s c₀m c₀p c₁m c₁p : ℂ) (n : ℤ) : ℍ[ℝ] :=
  quatOfComplexPair
    (-(2⁻¹ * discCircleRoot M ^ (-n) *
      (c₁m * (1 - s) * discCircleA1 M (-s) n + c₁p * (1 + s) * discCircleA1 M s n)))
    (2⁻¹ * discCircleRoot M ^ n *
      (c₀m * (1 + s) * discCircleA0 M (-s) n + c₀p * (1 - s) * discCircleA0 M s n))
theorem discCircleB_def (M : ℕ) (s c₀m c₀p c₁m c₁p : ℂ) (n : ℤ) :
    discCircleB M s c₀m c₀p c₁m c₁p n =
      quatOfComplexPair
        (-(2⁻¹ * discCircleRoot M ^ (-n) *
          (c₁m * (1 - s) * discCircleA1 M (-s) n + c₁p * (1 + s) * discCircleA1 M s n)))
        (2⁻¹ * discCircleRoot M ^ n *
          (c₀m * (1 + s) * discCircleA0 M (-s) n + c₀p * (1 - s) * discCircleA0 M s n)) := by rfl

/-- Relation $\alpha_1(M, s) = \omega_M \alpha_0(M, s)$ between the two complex mode bases. -/
theorem discCircleBase1_eq_omega_base0 (M : ℕ) (s : ℂ) :
    discCircleBase1 M s = discCircleRoot M * discCircleBase0 M s := by
  dsimp only [discCircleBase0, discCircleBase1]
  have hω := discCircleRoot_ne_zero M; field_simp [hω]; ring

private lemma discCircleBase0_mul_neg (M : ℕ) {μ : ℝ} {s : ℂ} (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) :
    discCircleBase0 M s * discCircleBase0 M (-s) =
      (discCircleRoot M)⁻¹ * (1 - (μ : ℂ) * ((‖1 - discCircleRoot M‖ ^ 2 : ℝ) : ℂ)) := by
  set ω := discCircleRoot M; have hω : ω ≠ 0 := discCircleRoot_ne_zero M
  have hs' : s * s = 1 - 4 * (μ : ℂ) := by simpa [sq] using hs
  rw [← one_sub_root_mul_one_sub_inv M]; dsimp only [discCircleBase0]
  calc (2⁻¹ * (ω⁻¹ * (1 - s) + (1 + s))) * (2⁻¹ * (ω⁻¹ * (1 - -s) + (1 + -s)))
      = 4⁻¹ * (ω⁻¹ * (ω⁻¹ * (1 - s * s) + 2 * (1 + s * s) + ω * (1 - s * s))) := by
          field_simp [hω]; ring
    _ = ω⁻¹ * (1 - (μ : ℂ) * ((1 - ω) * (1 - ω⁻¹))) := by rw [hs']; field_simp [hω]; ring

/-- Non-vanishing of `discCircleBase0 M s` when $\mu \neq m_M$ and $s^2 = 1 - 4\mu$. -/
theorem discCircleBase0_ne_zero {M : ℕ} {μ : ℝ} {s : ℂ}
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) (hnondeg : μ ≠ discCircleWeight M) :
    discCircleBase0 M s ≠ 0 := fun hz ↦ by
  have hprod := discCircleBase0_mul_neg M hs; rw [hz, zero_mul] at hprod
  have h1 : 1 - (μ : ℂ) * ((‖1 - discCircleRoot M‖ ^ 2 : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.1 hprod.symm).resolve_left (inv_ne_zero (discCircleRoot_ne_zero M))
  have h1r : 1 - μ * ‖1 - discCircleRoot M‖ ^ 2 = 0 := by exact_mod_cast h1
  exact hnondeg (eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h1r).symm)

/-- Non-vanishing of `discCircleBase1 M s` when $\mu \neq m_M$ and $s^2 = 1 - 4\mu$. -/
theorem discCircleBase1_ne_zero {M : ℕ} {μ : ℝ} {s : ℂ}
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) (hnondeg : μ ≠ discCircleWeight M) :
    discCircleBase1 M s ≠ 0 := by
  rw [discCircleBase1_eq_omega_base0]
  exact mul_ne_zero (discCircleRoot_ne_zero M) (discCircleBase0_ne_zero hs hnondeg)

/-- Mode recurrence $\omega^{-1} a_{1,n+2} - (1 + \omega^{-1}) a_{1,n+1} +
(1 - \mu |1 - \omega|^2) a_{1,n} = 0$ and forward difference for `discCircleA1`. -/
theorem discCircleA1_rec_and_diff (M : ℕ) {μ : ℝ} {s : ℂ}
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) (hnondeg : μ ≠ discCircleWeight M) (n : ℤ) :
    discDiff (discCircleA1 M s) n (n + 1) =
        2⁻¹ * (1 + s) * (1 - discCircleRoot M) * discCircleA1 M s n ∧
      (discCircleRoot M)⁻¹ * discCircleA1 M s (n + 2) -
        (1 + (discCircleRoot M)⁻¹) * discCircleA1 M s (n + 1) +
        ((1 - μ * ‖1 - discCircleRoot M‖ ^ 2 : ℝ) : ℂ) * discCircleA1 M s n = 0 := by
  set ω := discCircleRoot M; have hω : ω ≠ 0 := discCircleRoot_ne_zero M
  have hω_inv : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω
  have hb1 : discCircleBase1 M s ≠ 0 := discCircleBase1_ne_zero hs hnondeg
  refine ⟨by rw [discDiff_apply, discCircleA1_def, discCircleA1_def, zpow_add_one₀ hb1]
             dsimp only [discCircleBase1]; ring, ?_⟩
  set c_mu : ℂ := ((1 - μ * ‖1 - ω‖ ^ 2 : ℝ) : ℂ)
  have hc_mu : c_mu = 1 - (μ : ℂ) * ((‖1 - ω‖ ^ 2 : ℝ) : ℂ) := by dsimp [c_mu]; push_cast; rfl
  have hp : discCircleBase0 M s * discCircleBase0 M (-s) = ω⁻¹ * c_mu :=
    hc_mu ▸ discCircleBase0_mul_neg M hs
  have hb1_prod : discCircleBase1 M s * (ω + 1 - discCircleBase1 M s) = ω * c_mu := by
    rw [show ω + 1 - discCircleBase1 M s = discCircleBase1 M (-s) by dsimp [discCircleBase1]; ring,
      discCircleBase1_eq_omega_base0 M s, discCircleBase1_eq_omega_base0 M (-s)]
    linear_combination (ω ^ 2) * hp + (ω * c_mu) * hω_inv
  have hquad : ω⁻¹ * discCircleBase1 M s ^ 2 - (1 + ω⁻¹) * discCircleBase1 M s + c_mu = 0 := by
    linear_combination -ω⁻¹ * hb1_prod + (discCircleBase1 M s - c_mu) * hω_inv
  rw [discCircleA1_def, discCircleA1_def, discCircleA1_def,
    show n + 2 = n + 1 + 1 by ring, zpow_add_one₀ hb1, zpow_add_one₀ hb1]
  linear_combination (discCircleBase1 M s ^ n) * hquad

/-- For $M \ge 2$, $\mu \neq m$, and $s^2 = 1 - 4\mu$, `(discCircleA, discCircleB)` satisfies
`IsDiscCalDParallelInt` along `discJkCircle M`. -/
theorem isDiscCalDParallelInt_discCircleA_discCircleB {M : ℕ} (hM : 2 ≤ M) {μ : ℝ} {s : ℂ}
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) (hnondeg : μ ≠ discCircleWeight M) (c₀m c₀p c₁m c₁p : ℂ) :
    IsDiscCalDParallelInt (fun _ _ ↦ discCircleWeight M) μ (discJkCircle M)
      (discCircleA M s c₀m c₀p c₁m c₁p) (discCircleB M s c₀m c₀p c₁m c₁p) := by
  set ω := discCircleRoot M; have hω : ω ≠ 0 := discCircleRoot_ne_zero M
  have hω_inv : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω
  have h1mω : 1 - ω ≠ 0 := sub_ne_zero.2 (discCircleRoot_ne_one hM).symm
  have hs_neg : (-s) ^ 2 = 1 - 4 * (μ : ℂ) := by simpa using hs
  have hb0p : discCircleBase0 M s ≠ 0 := discCircleBase0_ne_zero hs hnondeg
  have hb0m : discCircleBase0 M (-s) ≠ 0 := discCircleBase0_ne_zero hs_neg hnondeg
  have hstep0 (σ : ℂ) (hσ_ne : discCircleBase0 M σ ≠ 0) (n : ℤ) :
      discDiff (discCircleA0 M σ) n (n + 1) = 2⁻¹ * (1 - σ) * (1 - ω⁻¹) * discCircleA0 M σ n := by
    rw [discDiff_apply, discCircleA0_def, discCircleA0_def, zpow_add_one₀ hσ_ne]
    dsimp only [discCircleBase0]; ring
  rw [discCalDParallelInt_iff_secondOrderRec (isDiscretePolarisedCurve_discJkCircle hM)]
  refine ⟨fun n ↦ ?_, (discJkCircle_secondOrderRec_iff hM μ _).2 fun n ↦ ?_⟩
  · obtain ⟨hstep1p, _⟩ := discCircleA1_rec_and_diff M hs hnondeg n
    obtain ⟨hstep1m, _⟩ := discCircleA1_rec_and_diff M hs_neg hnondeg n
    rw [inv_discDiff_discJkCircle_succ M n, neg_smul, neg_neg, discDiff_apply, discCircleA,
      discCircleA, quatOfComplexPair_sub]
    have hd0 : c₀m * discCircleA0 M (-s) n + c₀p * discCircleA0 M s n -
        (c₀m * discCircleA0 M (-s) (n + 1) + c₀p * discCircleA0 M s (n + 1)) =
        c₀m * discDiff (discCircleA0 M (-s)) n (n + 1) +
          c₀p * discDiff (discCircleA0 M s) n (n + 1) := by simp only [discDiff_apply]; ring
    have hd1 : c₁m * discCircleA1 M (-s) n + c₁p * discCircleA1 M s n -
        (c₁m * discCircleA1 M (-s) (n + 1) + c₁p * discCircleA1 M s (n + 1)) =
        c₁m * discDiff (discCircleA1 M (-s)) n (n + 1) +
          c₁p * discDiff (discCircleA1 M s) n (n + 1) := by simp only [discDiff_apply]; ring
    rw [hd0, hd1, hstep0 (-s) hb0m n, hstep0 s hb0p n, hstep1m, hstep1p,
      ← quatOfComplexPair_zero_left (ω ^ n * (1 - ω)), smul_mul_assoc, quatOfComplexPair_mul,
      smul_quatOfComplexPair]
    simp only [Complex.real_smul, zero_mul, zero_sub, star_zero]
    rw [discCircleB, quatOfComplexPair_inj]
    have hstar_fac : star (ω ^ n * (1 - ω)) = ω ^ (-n) * (1 - ω⁻¹) := by
      rw [star_mul, star_sub, star_one, star_discCircleRoot, ← starRingEnd_apply, map_zpow₀,
        starRingEnd_apply, star_discCircleRoot, inv_zpow, zpow_neg, mul_comm]
    have hsq_m : ((discCircleWeight M : ℂ)) * ((1 - ω) * (1 - ω⁻¹)) = 1 := by
      rw [one_sub_root_mul_one_sub_inv, discCircleWeight_def]; push_cast
      exact inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1mω)))
    refine ⟨?_, ?_⟩
    · rw [hstar_fac]; symm
      calc (discCircleWeight M : ℂ) * (-(ω ^ (-n) * (1 - ω⁻¹) *
            (c₁m * (2⁻¹ * (1 + -s) * (1 - ω) * discCircleA1 M (-s) n) +
              c₁p * (2⁻¹ * (1 + s) * (1 - ω) * discCircleA1 M s n))))
          = ((discCircleWeight M : ℂ) * ((1 - ω) * (1 - ω⁻¹))) *
              (-(2⁻¹ * ω ^ (-n) * (c₁m * (1 - s) * discCircleA1 M (-s) n +
                c₁p * (1 + s) * discCircleA1 M s n))) := by ring
        _ = _ := by rw [hsq_m, one_mul]
    · symm
      calc (discCircleWeight M : ℂ) * ((ω ^ n * (1 - ω)) *
            (c₀m * (2⁻¹ * (1 - -s) * (1 - ω⁻¹) * discCircleA0 M (-s) n) +
              c₀p * (2⁻¹ * (1 - s) * (1 - ω⁻¹) * discCircleA0 M s n)) + 0)
          = ((discCircleWeight M : ℂ) * ((1 - ω) * (1 - ω⁻¹))) *
              (2⁻¹ * ω ^ n * (c₀m * (1 + s) * discCircleA0 M (-s) n +
                c₀p * (1 - s) * discCircleA0 M s n)) := by ring
        _ = _ := by rw [hsq_m, one_mul]
  · set c_mu : ℂ := ((1 - μ * ‖1 - ω‖ ^ 2 : ℝ) : ℂ)
    have hc_mu : c_mu = 1 - (μ : ℂ) * ((‖1 - ω‖ ^ 2 : ℝ) : ℂ) := by dsimp [c_mu]; push_cast; rfl
    have hrec0 (σ : ℂ) (hσ_prod : discCircleBase0 M σ * discCircleBase0 M (-σ) = ω⁻¹ * c_mu)
        (hσ_ne : discCircleBase0 M σ ≠ 0) :
        ω * discCircleA0 M σ (n + 2) - (1 + ω) * discCircleA0 M σ (n + 1) +
          c_mu * discCircleA0 M σ n = 0 := by
      rw [show discCircleBase0 M (-σ) = ω⁻¹ + 1 - discCircleBase0 M σ by
        dsimp [discCircleBase0]; ring] at hσ_prod
      have hquad : ω * discCircleBase0 M σ ^ 2 - (1 + ω) * discCircleBase0 M σ + c_mu = 0 := by
        linear_combination -ω * hσ_prod + (discCircleBase0 M σ - c_mu) * hω_inv
      rw [discCircleA0_def, discCircleA0_def, discCircleA0_def,
        show n + 2 = n + 1 + 1 by ring, zpow_add_one₀ hσ_ne, zpow_add_one₀ hσ_ne]
      linear_combination (discCircleBase0 M σ ^ n) * hquad
    have hmul_c (z u v : ℂ) :
        complexToQuat z * quatOfComplexPair u v = quatOfComplexPair (z * u) (star z * v) := by
      rw [← quatOfComplexPair_zero_right z, quatOfComplexPair_mul]; simp
    have hstar_cmu : star c_mu = c_mu := Complex.conj_ofReal _
    rw [← complexToQuat_ofReal (1 - μ * ‖1 - ω‖ ^ 2), discCircleA, discCircleA, discCircleA,
      hmul_c, hmul_c, hmul_c, quatOfComplexPair_sub, quatOfComplexPair_add,
      show (0 : ℍ[ℝ]) = quatOfComplexPair 0 0 by simp, quatOfComplexPair_inj]
    change (ω * _ - _ + c_mu * _ = 0) ∧ (star ω * _ - star (1 + ω) * _ + star c_mu * _ = 0)
    rw [star_discCircleRoot, star_add, star_one, star_discCircleRoot, hstar_cmu]
    have hp_pos : discCircleBase0 M s * discCircleBase0 M (-s) = ω⁻¹ * c_mu :=
      hc_mu ▸ discCircleBase0_mul_neg M hs
    have hp_neg : discCircleBase0 M (-s) * discCircleBase0 M (- -s) = ω⁻¹ * c_mu := by
      rw [neg_neg, mul_comm]; exact hp_pos
    exact ⟨by linear_combination c₀m * hrec0 (-s) hp_neg hb0m + c₀p * hrec0 s hp_pos hb0p,
      by linear_combination c₁m * (discCircleA1_rec_and_diff M hs_neg hnondeg n).2 +
          c₁p * (discCircleA1_rec_and_diff M hs hnondeg n).2⟩

/-- Multiplier equality $(a_0^\pm)_M = (a_1^\pm)_M$ over one period $M$ of the discrete circle. -/
theorem discCircleA0_period_eq_discCircleA1_period (M : ℕ) (s : ℂ) :
    discCircleA0 M s (M : ℤ) = discCircleA1 M s (M : ℤ) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [discCircleA0_def, discCircleA1_def]
  · rw [discCircleA0_def, discCircleA1_def, discCircleBase1_eq_omega_base0, mul_zpow,
      discCircleRoot_zpow_period (Nat.pos_of_ne_zero hM), one_mul]

end Papers.arxiv_2307_02649
