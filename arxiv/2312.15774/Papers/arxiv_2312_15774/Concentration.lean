module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v2),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.CavityDeriv
public import Papers.arxiv_2312_15774.FixedPoint
public import Papers.arxiv_2312_15774.Recursion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Fixed-Point Cavity Operators and Overlap Concentration Bounds

This module specializes the cavity interpolation expectation, first derivative, signed replica
expansion, and exponential comparison inequality to the replica-symmetric fixed point
`(fixedPointP S β D h, fixedPointQ S β D h)`, proves the high-temperature second-moment overlap
concentration bound (`prop_ac21`), derives uniform higher-order centered overlap and truncated
overlap moment bounds (`lem_moment_bound`, `cor_moment_bound`) by strong induction on the moment
order, and records the resulting `isOrderNO` single-factor bounds.

## Main declarations

- **Fixed-point cavity operators and total sequence wrappers**: `nu0`, `nu0Deriv`, `lastSpinSeq`,
  `lastSpinProdSeq`, `overlapMinusSeq`, `nu0Seq`, `nu0DerivSeq`, `nu0_lastSpin_mul_eq`,
  `nu0_lastSpin_eq`, `nu0_lastSpinProd_eq_targetOverlap`, `lem_derivative`, `derivative_two`,
  `nu0Deriv_eq_sum_replicaSign`, `lem_exp_decay`, `nu0_le_exp_mul_nu`.
- **Second-moment concentration**: `nu_overlap_sub_targetOverlap_sq_le`, `prop_ac21_explicit`,
  `prop_ac21`.
- **Higher-order moment bounds**: `momentBoundConst`, `lem_moment_bound_explicit`,
  `lem_moment_bound`, `cor_moment_bound_uniform`, `cor_moment_bound`,
  `isOrderNO_nu_abs_overlap_sub_pow`, `isOrderNO_nu_abs_overlapMinusSeq_sub_pow`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v2`):
  - Section 1 (`\label{prop:ac21}`, lines 164–179): `prop_ac21_explicit`, `prop_ac21`.
  - Section 3 (`\label{lem:moment bound}`, lines 544–549; `\label{lem:derivative}`, lines
    568–575; `\label{derivative-2}`, lines 579–591; `\label{lem:exp decay}`, lines 601–604;
    `\label{cor: moment bound}`, lines 658–668): `lem_derivative`, `derivative_two`,
    `lem_exp_decay`, `lem_moment_bound`, `cor_moment_bound`.
-/

public section

open Finset Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 1. Fixed-Point Cavity Operators and Total Sequence Wrappers -/

/-- Decoupled cavity expectation $\nu_0(f)$ at `(fixedPointP S β D h, fixedPointQ S β D h)`. -/
noncomputable def nu0 {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) : ℝ :=
  nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) 0 f

theorem nu0_def {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) :
    nu0 hN β D h f = nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) 0 f := by rfl

/-- Decoupled cavity derivative $\nu'_0(f)$ at `(fixedPointP S β D h, fixedPointQ S β D h)`. -/
noncomputable def nu0Deriv {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (f : (Fin n → Config N S) → ℝ) : ℝ :=
  nuTZeroDeriv hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) f

theorem nu0Deriv_def {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) :
    nu0Deriv hN β D h f =
      nuTZeroDeriv hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) f := by rfl

/-- Totalized last-spin observable agreeing with `lastSpin hN` for `1 ≤ N` and `0` at `N = 0`. -/
noncomputable def lastSpinSeq {N S n : ℕ} (k : Fin n) (σ : Fin n → Config N S) : ℝ :=
  if hN : 1 ≤ N then lastSpin hN k σ else 0

@[simp] theorem lastSpinSeq_of_one_le {N S n : ℕ} (hN : 1 ≤ N) (k : Fin n)
    (σ : Fin n → Config N S) : lastSpinSeq k σ = lastSpin hN k σ := by simp [lastSpinSeq, hN]

/-- Totalized last-spin product agreeing with `lastSpinProd hN` for `1 ≤ N` and `0` at `N = 0`. -/
noncomputable def lastSpinProdSeq {N S n : ℕ} (k l : Fin n) (σ : Fin n → Config N S) : ℝ :=
  if hN : 1 ≤ N then lastSpinProd hN k l σ else 0

@[simp] theorem lastSpinProdSeq_of_one_le {N S n : ℕ} (hN : 1 ≤ N) (k l : Fin n)
    (σ : Fin n → Config N S) : lastSpinProdSeq k l σ = lastSpinProd hN k l σ := by
  simp [lastSpinProdSeq, hN]

/-- Totalized truncated overlap agreeing with `overlapMinus hN` for `1 ≤ N` and `0` at `N = 0`. -/
noncomputable def overlapMinusSeq {N S n : ℕ} (k l : Fin n) (σ : Fin n → Config N S) : ℝ :=
  if hN : 1 ≤ N then overlapMinus hN k l σ else 0

@[simp] theorem overlapMinusSeq_of_one_le {N S n : ℕ} (hN : 1 ≤ N) (k l : Fin n)
    (σ : Fin n → Config N S) : overlapMinusSeq k l σ = overlapMinus hN k l σ := by
  simp [overlapMinusSeq, hN]

/-- Totalized decoupled cavity expectation agreeing with `nu0 hN` for `1 ≤ N` and `0` at `N = 0`.
-/
noncomputable def nu0Seq (N : ℕ) {S n : ℕ} (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) : ℝ :=
  if hN : 1 ≤ N then nu0 hN β D h f else 0

@[simp] theorem nu0Seq_of_one_le {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (f : (Fin n → Config N S) → ℝ) : nu0Seq N β D h f = nu0 hN β D h f := by simp [nu0Seq, hN]

/-- Totalized decoupled cavity derivative agreeing with `nu0Deriv hN` for `1 ≤ N` and `0` at
`N = 0`. -/
noncomputable def nu0DerivSeq (N : ℕ) {S n : ℕ} (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) : ℝ :=
  if hN : 1 ≤ N then nu0Deriv hN β D h f else 0

@[simp] theorem nu0DerivSeq_of_one_le {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (f : (Fin n → Config N S) → ℝ) : nu0DerivSeq N β D h f = nu0Deriv hN β D h f := by
  simp [nu0DerivSeq, hN]

@[simp] theorem nu0_const {N S n : ℕ} (hN : 1 ≤ N) (β D h c : ℝ) :
    nu0 (N := N) (S := S) (n := n) hN β D h (fun _ ↦ c) = c := nuT_const hN β D h _ _ 0 c
@[simp] theorem nu0_zero {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) :
    nu0 (N := N) (S := S) (n := n) hN β D h (0 : (Fin n → Config N S) → ℝ) = 0 :=
  nu0_const hN β D h 0
theorem nu0_add {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (f₁ f₂ : (Fin n → Config N S) → ℝ) :
    nu0 hN β D h (fun σ ↦ f₁ σ + f₂ σ) = nu0 hN β D h f₁ + nu0 hN β D h f₂ :=
  nuT_add hN β D h _ _ 0 f₁ f₂
theorem nu0_neg {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) :
    nu0 hN β D h (fun σ ↦ -f σ) = -nu0 hN β D h f := nuT_neg hN β D h _ _ 0 f
theorem nu0_sub {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (f₁ f₂ : (Fin n → Config N S) → ℝ) :
    nu0 hN β D h (fun σ ↦ f₁ σ - f₂ σ) = nu0 hN β D h f₁ - nu0 hN β D h f₂ :=
  nuT_sub hN β D h _ _ 0 f₁ f₂
theorem nu0_const_mul {N S n : ℕ} (hN : 1 ≤ N) (β D h c : ℝ) (f : (Fin n → Config N S) → ℝ) :
    nu0 hN β D h (fun σ ↦ c * f σ) = c * nu0 hN β D h f := nuT_const_mul hN β D h _ _ 0 c f
theorem nu0_mul_const {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) (c : ℝ) :
    nu0 hN β D h (fun σ ↦ f σ * c) = nu0 hN β D h f * c := nuT_mul_const hN β D h _ _ 0 f c
theorem nu0_div_const {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) (c : ℝ) :
    nu0 hN β D h (fun σ ↦ f σ / c) = nu0 hN β D h f / c := nuT_div_const hN β D h _ _ 0 f c
theorem nu0_finset_sum {ι : Type*} {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (s : Finset ι)
    (f : ι → (Fin n → Config N S) → ℝ) :
    nu0 hN β D h (fun σ ↦ ∑ i ∈ s, f i σ) = ∑ i ∈ s, nu0 hN β D h (f i) :=
  nuT_finset_sum hN β D h _ _ 0 s f
theorem nu0_nonneg {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) {f : (Fin n → Config N S) → ℝ}
    (hf : ∀ σ, 0 ≤ f σ) : 0 ≤ nu0 hN β D h f := nuT_nonneg hN β D h _ _ 0 hf
theorem nu0_mono {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) {f₁ f₂ : (Fin n → Config N S) → ℝ}
    (hle : ∀ σ, f₁ σ ≤ f₂ σ) : nu0 hN β D h f₁ ≤ nu0 hN β D h f₂ := nuT_mono hN β D h _ _ 0 hle
theorem abs_nu0_le_of_bdd {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) {f : (Fin n → Config N S) → ℝ}
    {C : ℝ} (hf : ∀ σ, |f σ| ≤ C) : |nu0 hN β D h f| ≤ C := abs_nuT_le_of_bdd hN β D h _ _ 0 hf
theorem nu0_comp_equiv {N S m n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (e : Fin m ≃ Fin n)
    (f : (Fin m → Config N S) → ℝ) : nu0 hN β D h (fun σ ↦ f (σ ∘ e)) = nu0 hN β D h f :=
  nuT_comp_equiv hN β D h _ _ 0 e f
theorem nu0_reindex {N S m n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (e : Fin m ↪ Fin n)
    (f : (Fin m → Config N S) → ℝ) : nu0 hN β D h (fun σ ↦ f (σ ∘ e)) = nu0 hN β D h f :=
  nuT_reindex hN β D h _ _ 0 e f

/-- Decoupling of `nu0` on a product of a last-spin observable and an observable depending only on
the first `N - 1` sites. -/
theorem nu0_lastSpin_mul_eq {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (F : (Fin n → Spin S) → ℝ) (G : (Fin n → Config N S) → ℝ)
    (hG : ∀ σ τ : Fin n → Config N S,
      (∀ r : Fin n, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → G σ = G τ) :
    nu0 hN β D h (fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * G σ) =
      nu0Fixed β D h F * nu0 hN β D h G :=
  nuT_zero_lastSpin_mul_eq hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) F G hG

/-- Evaluation of `nu0` on a pure last-spin observable in terms of `nu0Fixed`. -/
theorem nu0_lastSpin_eq {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (F : (Fin n → Spin S) → ℝ) :
    nu0 hN β D h (fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN))) = nu0Fixed β D h F :=
  nuT_zero_lastSpin_eq hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) F

/-- At the replica-symmetric fixed point (`0 ≤ β < betaTilde S`), the decoupled cavity expectation
of the last-spin product $\epsilon_{k, l}$ equals `targetOverlap S β D h k l`. -/
theorem nu0_lastSpinProd_eq_targetOverlap {N S n : ℕ} (hN : 1 ≤ N) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (k l : Fin n) :
    nu0 (N := N) (S := S) hN β D h (lastSpinProd hN k l) = targetOverlap S β D h k l :=
  nuT_zero_lastSpinProd_eq_targetOverlap hN D h hβ0 hβ k l

theorem nu0Deriv_add {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (f₁ f₂ : (Fin n → Config N S) → ℝ) :
    nu0Deriv hN β D h (fun σ ↦ f₁ σ + f₂ σ) = nu0Deriv hN β D h f₁ + nu0Deriv hN β D h f₂ := by
  simp only [nu0Deriv_def, nuTZeroDeriv_def]; exact nuTDerivGen_add hN β D h _ _ 0 f₁ f₂
theorem nu0Deriv_const_mul {N S n : ℕ} (hN : 1 ≤ N) (β D h c : ℝ) (f : (Fin n → Config N S) → ℝ) :
    nu0Deriv hN β D h (fun σ ↦ c * f σ) = c * nu0Deriv hN β D h f := by
  simp only [nu0Deriv_def, nuTZeroDeriv_def]; exact nuTDerivGen_const_mul hN β D h _ _ 0 c f
theorem nu0Deriv_neg {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) :
    nu0Deriv hN β D h (fun σ ↦ -f σ) = -nu0Deriv hN β D h f := by
  simp only [nu0Deriv_def, nuTZeroDeriv_def]; exact nuTDerivGen_neg hN β D h _ _ 0 f
theorem nu0Deriv_sub {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (f₁ f₂ : (Fin n → Config N S) → ℝ) :
    nu0Deriv hN β D h (fun σ ↦ f₁ σ - f₂ σ) = nu0Deriv hN β D h f₁ - nu0Deriv hN β D h f₂ := by
  simp only [nu0Deriv_def, nuTZeroDeriv_def]; exact nuTDerivGen_sub hN β D h _ _ 0 f₁ f₂
theorem nu0Deriv_finset_sum {ι : Type*} {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (s : Finset ι)
    (f : ι → (Fin n → Config N S) → ℝ) :
    nu0Deriv hN β D h (fun σ ↦ ∑ i ∈ s, f i σ) = ∑ i ∈ s, nu0Deriv hN β D h (f i) := by
  simp only [nu0Deriv_def, nuTZeroDeriv_def]; exact nuTDerivGen_finset_sum hN β D h _ _ 0 s f

/-- Cavity differentiation formula (`\label{lem:derivative}`) specialized to the replica-symmetric
fixed point `(fixedPointP S β D h, fixedPointQ S β D h)` for $t \in (0, 1)$. -/
theorem lem_derivative {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (f : (Fin n → Config N S) → ℝ) :
    2 * deriv (fun s ↦ nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) s f) t =
      β ^ 2 * ∑ k : Fin n, ∑ l : Fin n,
          nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t (fun σ : Fin n → Config N S ↦
            lastSpinProd hN k l σ * (overlapMinus hN k l σ - targetOverlap S β D h k l) * f σ) -
        2 * β ^ 2 * ∑ k : Fin n, ∑ l : Fin n,
          nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
            (fun σ : Fin (n + n) → Config N S ↦
              lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
                (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - fixedPointQ S β D h) *
                f (σ ∘ Fin.castAdd n)) +
        β ^ 2 * (n : ℝ) * ((n : ℝ) + 1) *
          nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
            (fun σ : Fin (n + 2) → Config N S ↦
              lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ *
                (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ - fixedPointQ S β D h) *
                f (σ ∘ Fin.castAdd 2)) -
        β ^ 2 * (n : ℝ) *
          nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
            (fun σ : Fin (n + 2) → Config N S ↦
              lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ *
                (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ - fixedPointP S β D h) *
                f (σ ∘ Fin.castAdd 2)) :=
  lem_derivative_gen hN β D h _ _ (fixedPointQ_nonneg S β D h) ht f

/-- Signed $4n$-replica cavity derivative identity (`\label{derivative-2}`) at the
replica-symmetric fixed point for $t \in (0, 1)$. -/
theorem derivative_two {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (f : (Fin n → Config N S) → ℝ) :
    deriv (fun s ↦ nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) s f) t =
      (β ^ 2 / 2) * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), replicaSign n a b *
        (nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
            (fun σ : Fin (4 * n) → Config N S ↦
              let ca := Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a)
              let cb := Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b)
              lastSpinProd hN ca cb σ * (overlapMinus hN ca cb σ - targetOverlap S β D h ca cb) *
                f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n))) -
          nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
            (fun σ : Fin (4 * n) → Config N S ↦
              let na := Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a)
              let nb := Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b)
              lastSpinProd hN na nb σ * (overlapMinus hN na nb σ - targetOverlap S β D h na nb) *
                f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n)))) :=
  derivative_two_gen hN β D h _ _ (fixedPointQ_nonneg S β D h) ht f

/-- Signed $4n$-replica expansion of `nu0Deriv hN β D h f` at the replica-symmetric fixed point. -/
theorem nu0Deriv_eq_sum_replicaSign {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    nu0Deriv hN β D h f =
      (β ^ 2 / 2) * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), replicaSign n a b *
        (nu0 hN β D h (fun σ : Fin (4 * n) → Config N S ↦
            let ca := Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a)
            let cb := Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b)
            lastSpinProd hN ca cb σ * (overlapMinus hN ca cb σ - targetOverlap S β D h ca cb) *
              f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n))) -
          nu0 hN β D h (fun σ : Fin (4 * n) → Config N S ↦
            let na := Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a)
            let nb := Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b)
            lastSpinProd hN na nb σ * (overlapMinus hN na nb σ - targetOverlap S β D h na nb) *
              f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n)))) :=
  nuTZeroDeriv_eq_sum_replicaSign hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) f

/-- Exponential comparison inequality (`\label{lem:exp decay}`) at the replica-symmetric fixed
point for any nonnegative $n$-replica observable $f$ and $t \in [0, 1]$. -/
theorem lem_exp_decay {N S n : ℕ} (hN : 1 ≤ N) (β D h t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {f : (Fin n → Config N S) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t f ≤
      Real.exp (6 * (n : ℝ) ^ 2 * β ^ 2 * (S : ℝ) ^ 4) * nu β D h f :=
  lem_exp_decay_gen hN β D h _ _ t (fixedPointP_nonneg S β D h) (fixedPointP_le S β D h)
    (fixedPointQ_nonneg S β D h) (fixedPointQ_le S β D h) ht0 ht1 hf

/-- Comparison between the decoupled cavity expectation `nu0` and the annealed expectation `nu` for
nonnegative observables. -/
theorem nu0_le_exp_mul_nu {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) {f : (Fin n → Config N S) → ℝ}
    (hf : ∀ σ, 0 ≤ f σ) :
    nu0 hN β D h f ≤ Real.exp (6 * (n : ℝ) ^ 2 * β ^ 2 * (S : ℝ) ^ 4) * nu β D h f :=
  lem_exp_decay hN β D h 0 le_rfl zero_le_one hf

/-! ### 2. Elementary Moment Inequalities and Cavity Moment Machinery -/

/-- Absolute-value bound $|\nu(f)| \le \nu(|f|)$. -/
theorem abs_nu_le_nu_abs {N S n : ℕ} (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) :
    |nu β D h f| ≤ nu β D h (fun σ ↦ |f σ|) :=
  abs_le.mpr ⟨by rw [← nu_neg]; exact nu_mono β D h fun σ ↦ neg_le_of_neg_le (neg_le_abs (f σ)),
    nu_mono β D h fun σ ↦ le_abs_self (f σ)⟩

/-- Absolute-value bound $|\nu_t(f)| \le \nu_t(|f|)$. -/
theorem abs_nuT_le_nuT_abs {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    |nuT hN β D h p q t f| ≤ nuT hN β D h p q t (fun σ ↦ |f σ|) :=
  abs_le.mpr ⟨by rw [← nuT_neg]; exact nuT_mono hN β D h p q t fun σ ↦
      neg_le_of_neg_le (neg_le_abs (f σ)),
    nuT_mono hN β D h p q t fun σ ↦ le_abs_self (f σ)⟩

/-- Absolute-value bound $|\nu_0(f)| \le \nu_0(|f|)$. -/
theorem abs_nu0_le_nu0_abs {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) :
    |nu0 hN β D h f| ≤ nu0 hN β D h (fun σ ↦ |f σ|) :=
  abs_nuT_le_nuT_abs hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) 0 f

/-- Jensen / Cauchy-Schwarz inequality $(\nu(f))^2 \le \nu(f^2)$ for annealed expectations. -/
theorem sq_nu_le_nu_sq {N S n : ℕ} (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) :
    (nu β D h f) ^ 2 ≤ nu β D h (fun σ ↦ (f σ) ^ 2) := by
  set c : ℝ := nu β D h f
  have h0 : 0 ≤ nu β D h (fun σ ↦ (f σ - c) ^ 2) := nu_nonneg β D h fun _ ↦ sq_nonneg _
  rw [show (fun σ : Fin n → Config N S ↦ (f σ - c) ^ 2) = fun σ ↦ (f σ) ^ 2 - (2 * c) * f σ + c ^ 2
    by ext σ; ring, nu_add, nu_sub, nu_const_mul, nu_const] at h0
  nlinarith

/-- Square-root moment bound $|\nu(f)| \le \sqrt{\nu(f^2)}$. -/
theorem abs_nu_le_sqrt_nu_sq {N S n : ℕ} (β D h : ℝ) (f : (Fin n → Config N S) → ℝ) :
    |nu β D h f| ≤ Real.sqrt (nu β D h (fun σ ↦ (f σ) ^ 2)) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_nu_le_nu_sq β D h f)

/-- Truncated overlap $R^-_{k, l}$ depends only on the first $N - 1$ sites. -/
theorem overlapMinus_eq_of_eq_init {N S n : ℕ} (hN : 1 ≤ N) (k l : Fin n)
    {σ τ : Fin n → Config N S}
    (hinit : ∀ r : Fin n, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) :
    overlapMinus hN k l σ = overlapMinus hN k l τ := by
  rw [overlapMinus_eq_sum_init hN k l σ, overlapMinus_eq_sum_init hN k l τ]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hinit k (Fin.castLT i (by omega)) i.isLt, hinit l (Fin.castLT i (by omega)) i.isLt]

private lemma beta_sq_mul_S_pow_four_lt (S : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    β ^ 2 * (S : ℝ) ^ 4 < 1 / 256 := by
  have hβ' : β < 1 / (16 * ((S : ℝ) + 1) ^ 2) := by rwa [betaTilde_def] at hβ
  have hsq := pow_lt_pow_left₀ hβ' hβ0 (by decide : 2 ≠ 0)
  have h4 : (S : ℝ) ^ 4 ≤ ((S : ℝ) + 1) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg S) (le_of_lt (lt_add_one _)) 4
  have hne : ((S : ℝ) + 1) ≠ 0 := by positivity
  calc
    β ^ 2 * (S : ℝ) ^ 4 ≤ β ^ 2 * ((S : ℝ) + 1) ^ 4 := mul_le_mul_of_nonneg_left h4 (sq_nonneg β)
    _ < (1 / (16 * ((S : ℝ) + 1) ^ 2)) ^ 2 * ((S : ℝ) + 1) ^ 4 :=
      mul_lt_mul_of_pos_right hsq (by positivity)
    _ = 1 / 256 := by field_simp [hne]; ring

private lemma exp_le_two_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  exact (Real.exp_le_exp.mpr hx).trans (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])

private lemma targetOverlap_comp_emb {S n m : ℕ} (β D h : ℝ) (e : Fin n ↪ Fin m) (k l : Fin n) :
    targetOverlap S β D h (e k) (e l) = targetOverlap S β D h k l := by
  by_cases hkl : k = l
  · subst hkl; simp
  · rw [targetOverlap_of_ne S β D h (e.injective.ne hkl), targetOverlap_of_ne S β D h hkl]

private lemma abs_lastSpinProd_sub_targetOverlap_le {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (k l : Fin n) (σ : Fin n → Config N S) :
    |lastSpinProd hN k l σ - targetOverlap S β D h k l| ≤ 2 * (S : ℝ) ^ 2 := by
  have := abs_lastSpinProd_le hN k l σ; have := abs_targetOverlap_le S β D h k l
  linarith [abs_sub (lastSpinProd hN k l σ) (targetOverlap S β D h k l)]

private lemma abs_overlapMinus_sub_le {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (k l : Fin n) (σ : Fin n → Config N S) :
    |overlapMinus hN k l σ - targetOverlap S β D h k l| ≤
      |overlap k l σ - targetOverlap S β D h k l| + (S : ℝ) ^ 2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show overlapMinus hN k l σ - targetOverlap S β D h k l =
      (overlap k l σ - targetOverlap S β D h k l) - lastSpinProd hN k l σ / (N : ℝ) by
    rw [overlapMinus_def]; ring]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_div, abs_of_pos hN_pos]
  exact div_le_div_of_nonneg_right (abs_lastSpinProd_le hN k l σ) hN_pos.le

private lemma add_pow_le_three_mul {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {m : ℕ} (hm : 1 ≤ m) :
    (u + v) ^ m ≤ 3 * u ^ m + ((m : ℝ) + 1) ^ (m - 1) * v ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hconv := (convexOn_pow m).2 (show 0 ≤ ((m : ℝ) + 1) / (m : ℝ) * u by positivity)
    (show 0 ≤ ((m : ℝ) + 1) * v by positivity) (show 0 ≤ (m : ℝ) / ((m : ℝ) + 1) by positivity)
    (show 0 ≤ 1 / ((m : ℝ) + 1) by positivity) (by field_simp [hm1_pos.ne'])
  simp only [smul_eq_mul] at hconv
  rw [show (m : ℝ) / ((m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ) * u) +
      1 / ((m : ℝ) + 1) * (((m : ℝ) + 1) * v) = u + v by field_simp [hm_pos.ne', hm1_pos.ne'],
    mul_pow, mul_pow, show ((m : ℝ) + 1) / (m : ℝ) = 1 + 1 / (m : ℝ) by field_simp [hm_pos.ne'],
    show (1 + 1 / (m : ℝ)) ^ m = (1 + 1 / (m : ℝ)) ^ (m - 1) * (1 + 1 / (m : ℝ)) by
      rw [← pow_succ, Nat.sub_add_cancel hm],
    show ((m : ℝ) + 1) ^ m = ((m : ℝ) + 1) ^ (m - 1) * ((m : ℝ) + 1) by
      rw [← pow_succ, Nat.sub_add_cancel hm]] at hconv
  have hax : (m : ℝ) / ((m : ℝ) + 1) * ((1 + 1 / (m : ℝ)) ^ (m - 1) * (1 + 1 / (m : ℝ)) * u ^ m) =
      (1 + 1 / (m : ℝ)) ^ (m - 1) * u ^ m := by field_simp [hm_pos.ne', hm1_pos.ne']
  have hby : 1 / ((m : ℝ) + 1) * (((m : ℝ) + 1) ^ (m - 1) * ((m : ℝ) + 1) * v ^ m) =
      ((m : ℝ) + 1) ^ (m - 1) * v ^ m := by field_simp [hm1_pos.ne']
  have h12 : (1 + 1 / (m : ℝ)) ^ (m - 1) ≤ 3 := calc
    _ ≤ (1 + 1 / (m : ℝ)) ^ m :=
      pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]) (Nat.sub_le m 1)
    _ ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (m : ℝ))]) m
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp [hm_pos.ne']
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  linarith [mul_le_mul_of_nonneg_right h12 (pow_nonneg hu m)]

private lemma abs_pow_sub_pow_le (a b : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    |a ^ r - b ^ r| ≤ (r : ℝ) * |a - b| * (|a| + |a - b|) ^ (r - 1) := by
  rw [show a ^ r - b ^ r = (a - b) * ∑ i ∈ Finset.range r, a ^ i * b ^ (r - 1 - i) by
    rw [mul_comm, geom_sum₂_mul], abs_mul]
  have ha : |a| ≤ |a| + |a - b| := le_add_of_nonneg_right (abs_nonneg _)
  have hb : |b| ≤ |a| + |a - b| := by simpa [sub_sub_cancel] using abs_sub a (a - b)
  have hsum : |∑ i ∈ Finset.range r, a ^ i * b ^ (r - 1 - i)| ≤
      (r : ℝ) * (|a| + |a - b|) ^ (r - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ i ∈ Finset.range r, |a ^ i * b ^ (r - 1 - i)|
        ≤ ∑ _i ∈ Finset.range r, (|a| + |a - b|) ^ (r - 1) := Finset.sum_le_sum fun i hi ↦ by
          have hi' : i < r := Finset.mem_range.mp hi
          rw [abs_mul, abs_pow, abs_pow]
          exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha i)
            (pow_le_pow_left₀ (abs_nonneg _) hb _) (by positivity) (by positivity)).trans_eq
            (by rw [← pow_add]; congr 1; omega)
      _ = (r : ℝ) * (|a| + |a - b|) ^ (r - 1) := by simp
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by ring)

private lemma young_nat_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {r : ℕ} (hr : 1 ≤ r) :
    x * y ^ (r - 1) ≤ (1 / (r : ℝ)) * x ^ r + (((r : ℝ) - 1) / (r : ℝ)) * y ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : 0 ≤ (r : ℝ) - 1 := by have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr; linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
    (div_nonneg hsub hr_pos.le) (pow_nonneg hx r) (pow_nonneg hy r)
    (by field_simp [hr_pos.ne']; ring)
  refine le_trans ?_ hgm
  rw [← Real.rpow_natCast x r, ← Real.rpow_natCast y r, ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    show (r : ℝ) * (1 / (r : ℝ)) = 1 by field_simp [hr_pos.ne'],
    show (r : ℝ) * (((r : ℝ) - 1) / (r : ℝ)) = ((r - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hr, Nat.cast_one]; field_simp [hr_pos.ne'],
    Real.rpow_one, Real.rpow_natCast]

private lemma nuT_overlap_sub_pow_eq_canonical {N S n : ℕ} (hN : 1 ≤ N) (β D h t : ℝ)
    (k l : Fin n) (m : ℕ) :
    nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
        (fun σ : Fin n → Config N S ↦ (overlap k l σ - targetOverlap S β D h k l) ^ m) =
      if k = l then nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
          (fun σ : Fin 1 → Config N S ↦ (overlap 0 0 σ - fixedPointP S β D h) ^ m)
      else nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
          (fun σ : Fin 2 → Config N S ↦ (overlap 0 1 σ - fixedPointQ S β D h) ^ m) := by
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte, targetOverlap_self]
    let e : Fin 1 ↪ Fin n := ⟨fun _ ↦ k, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    rw [← nuT_reindex hN β D h _ _ t e]
    exact congrArg _ (funext fun σ ↦ by
      have h0 : e 0 = k := rfl; simp [overlap_def, Function.comp_apply, h0])
  · simp only [hkl, ↓reduceIte, targetOverlap_of_ne S β D h hkl]
    let e : Fin 2 ↪ Fin n :=
      ⟨![k, l], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    rw [← nuT_reindex hN β D h _ _ t e]
    exact congrArg _ (funext fun σ ↦ by
      have h0 : e 0 = k := rfl; have h1 : e 1 = l := rfl
      simp [overlap_def, Function.comp_apply, h0, h1])

private lemma nu_overlap_sub_pow_eq_canonical {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (k l : Fin n) (m : ℕ) :
    nu (N := N) (S := S) β D h
        (fun σ : Fin n → Config N S ↦ (overlap k l σ - targetOverlap S β D h k l) ^ m) =
      if k = l then
        nu (N := N) (S := S) (n := 1) β D h (fun σ ↦ (overlap 0 0 σ - fixedPointP S β D h) ^ m)
      else
        nu (N := N) (S := S) (n := 2) β D h
          (fun σ ↦ (overlap 0 1 σ - fixedPointQ S β D h) ^ m) := by
  simpa [nuT_one_eq_nu] using nuT_overlap_sub_pow_eq_canonical hN β D h 1 k l m

private lemma nuT_overlap_sub_pow_le_two_mul_max {N S m : ℕ} (hN : 1 ≤ N) {β : ℝ} (D h t : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : Fin m) (k : ℕ) :
    nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t
        (fun σ : Fin m → Config N S ↦ (overlap a b σ - targetOverlap S β D h a b) ^ (2 * k)) ≤
      2 * max
        (nu (N := N) (S := S) (n := 2) β D h
          (fun σ ↦ (overlap 0 1 σ - fixedPointQ S β D h) ^ (2 * k)))
        (nu (N := N) (S := S) (n := 1) β D h
          (fun σ ↦ (overlap 0 0 σ - fixedPointP S β D h) ^ (2 * k))) := by
  have hbd := beta_sq_mul_S_pow_four_lt S hβ0 hβ
  have hnn : ∀ x : ℝ, 0 ≤ x ^ (2 * k) := fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k
  rw [nuT_overlap_sub_pow_eq_canonical hN β D h t a b (2 * k)]; split_ifs
  · exact (lem_exp_decay hN β D h t ht0 ht1 (fun _ ↦ hnn _)).trans
      (mul_le_mul (exp_le_two_of_le_half (by norm_num; linarith)) (le_max_right _ _)
        (nu_nonneg β D h fun _ ↦ hnn _) zero_le_two)
  · exact (lem_exp_decay hN β D h t ht0 ht1 (fun _ ↦ hnn _)).trans
      (mul_le_mul (exp_le_two_of_le_half (by norm_num; linarith)) (le_max_left _ _)
        (nu_nonneg β D h fun _ ↦ hnn _) zero_le_two)

private lemma nuTDerivGen_abs_le_of_term_bound {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t B : ℝ)
    (f : (Fin n → Config N S) → ℝ)
    (hterm : ∀ {m : ℕ} (a b : Fin m) (e : Fin n ↪ Fin m),
      |nuT hN β D h p q t (fun σ : Fin m → Config N S ↦
          lastSpinProd hN a b σ * (overlapMinus hN a b σ - targetOverlapGen p q a b) *
            f (σ ∘ e))| ≤ B) :
    |nuTDerivGen hN β D h p q t f| ≤ (2 * (n : ℝ) ^ 2 + (n : ℝ)) * β ^ 2 * B := by
  have hsum2 : ∀ g : Fin n → Fin n → ℝ, (∀ k l, |g k l| ≤ B) →
      |∑ k : Fin n, ∑ l : Fin n, g k l| ≤ (n : ℝ) ^ 2 * B := fun g hg ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ hg k l)).trans_eq
      (by simp [sq, mul_assoc]))
  have h1 := hsum2 _ fun k l ↦ by
    simpa [Function.comp_def] using hterm k l (Function.Embedding.refl (Fin n))
  have h2 := hsum2 _ fun k l ↦ by
    have hne : Fin.castAdd n k ≠ Fin.natAdd n l := fun heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    have hb := hterm (Fin.castAdd n k) (Fin.natAdd n l) (Fin.castAddEmb n)
    simp_rw [targetOverlapGen_of_ne p q hne, Fin.coe_castAddEmb] at hb; exact hb
  have h3 := hterm (Fin.natAdd n 0) (Fin.natAdd n 1) (Fin.castAddEmb 2)
  have hne01 : Fin.natAdd n (0 : Fin 2) ≠ Fin.natAdd n 1 := fun heq ↦ by
    have := congrArg Fin.val heq; simp at this
  simp_rw [targetOverlapGen_of_ne p q hne01, Fin.coe_castAddEmb] at h3
  have h4 := hterm (Fin.natAdd n 0) (Fin.natAdd n 0) (Fin.castAddEmb 2)
  simp_rw [targetOverlapGen_self, Fin.coe_castAddEmb] at h4
  have htri : ∀ a b c d : ℝ, |a - b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_sub (a - b + c) d, abs_add_le (a - b) c, abs_sub a b]
  rw [nuTDerivGen_def]; refine (htri _ _ _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2), abs_mul, abs_of_nonneg (sq_nonneg β),
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1)),
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (β ^ 2 / 2) * (n : ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β ^ 2 / 2),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg β),
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1)),
    mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (β ^ 2 / 2) * (n : ℝ))]

private lemma nu0_lastSpinProd_sub_mul_overlapMinus_pow_eq_zero {N S n : ℕ} (hN : 1 ≤ N)
    {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (k l : Fin n) (r : ℕ) :
    nu0 hN β D h (fun σ : Fin n → Config N S ↦
        (lastSpinProd hN k l σ - targetOverlap S β D h k l) *
          (overlapMinus hN k l σ - targetOverlap S β D h k l) ^ r) = 0 := by
  let F : (Fin n → Spin S) → ℝ := fun s ↦
    Spin.toReal (s k) * Spin.toReal (s l) - targetOverlap S β D h k l
  let G : (Fin n → Config N S) → ℝ := fun σ ↦
    (overlapMinus hN k l σ - targetOverlap S β D h k l) ^ r
  rw [show (fun σ : Fin n → Config N S ↦ (lastSpinProd hN k l σ - targetOverlap S β D h k l) *
        (overlapMinus hN k l σ - targetOverlap S β D h k l) ^ r) =
      fun σ ↦ F (fun i ↦ σ i (lastSiteIdx hN)) * G σ by
    ext σ; simp [F, G, lastSpinProd_def, lastSpin_def, lastSiteIdx_def],
    nu0_lastSpin_mul_eq hN β D h F G fun σ τ hinit ↦ by
      dsimp only [G]; rw [overlapMinus_eq_of_eq_init hN k l hinit]]
  have hF0 : nu0Fixed β D h F = 0 := by
    rw [nu0Fixed_def]
    change nu0Single β D h _ _ (fun s ↦
      Spin.toReal (s k) * Spin.toReal (s l) - targetOverlap S β D h k l) = 0
    rw [nu0Single_sub, nu0Single_const]
    have hsp := nu0Single_spinProd_eq_targetOverlap S D h hβ0 hβ k l
    rw [nu0Fixed_def] at hsp; linarith
  rw [hF0, zero_mul]

private lemma cavity_moment_bound_raw {N S n k : ℕ} (hN : 1 ≤ N) (hn : n ≤ 2) (hk : 1 ≤ k)
    {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (l l' : Fin n) :
    let M := max
      (nu (N := N) (S := S) (n := 2) β D h
        (fun σ ↦ (overlap 0 1 σ - fixedPointQ S β D h) ^ (2 * k)))
      (nu (N := N) (S := S) (n := 1) β D h
        (fun σ ↦ (overlap 0 0 σ - fixedPointP S β D h) ^ (2 * k)))
    |nu (N := N) (S := S) β D h (fun σ : Fin n → Config N S ↦
      (lastSpinProd hN l l' σ - targetOverlap S β D h l l') *
        (overlapMinus hN l l' σ - targetOverlap S β D h l l') ^ (2 * k - 1))| ≤
      (1 / 2) * M + 20 * (β ^ 2 * (S : ℝ) ^ 4) *
        (((2 * k : ℝ) + 1) ^ (2 * k - 1) * ((S : ℝ) ^ 2 / (N : ℝ)) ^ (2 * k)) := by
  intro M; set Q := targetOverlap S β D h l l'; set p := fixedPointP S β D h
  set q := fixedPointQ S β D h; have hbd := beta_sq_mul_S_pow_four_lt S hβ0 hβ
  have hM_nn : 0 ≤ M := le_trans (nu_nonneg β D h fun _ ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k) (le_max_left _ _)
  let F : (Fin n → Config N S) → ℝ :=
    fun σ ↦ (lastSpinProd hN l l' σ - Q) * (overlapMinus hN l l' σ - Q) ^ (2 * k - 1)
  have hF0 : nu0 hN β D h F = 0 := by
    simpa [F, Q] using
      nu0_lastSpinProd_sub_mul_overlapMinus_pow_eq_zero hN D h hβ0 hβ l l' (2 * k - 1)
  change |nu β D h F| ≤ _
  rw [show nu β D h F = nu β D h F - nuT hN β D h p q 0 F by rw [← nu0_def, hF0, sub_zero]]
  refine abs_nu_sub_nuT_zero_le hN β D h p q (fixedPointQ_nonneg S β D h) fun t ht ↦ ?_
  let E : ℝ := ((2 * k : ℝ) + 1) ^ (2 * k - 1) * ((S : ℝ) ^ 2 / (N : ℝ)) ^ (2 * k)
  let B : ℝ := 12 * (S : ℝ) ^ 4 * M + 2 * (S : ℝ) ^ 4 * E
  have hderiv := nuTDerivGen_abs_le_of_term_bound hN β D h p q t B F fun {m} a b e ↦ ?_
  · have hn_coef : 2 * (n : ℝ) ^ 2 + (n : ℝ) ≤ 10 := by
      have : (n : ℝ) ≤ 2 := Nat.cast_le.mpr hn; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hB0 : 0 ≤ B := by positivity
    calc
      |nuTDerivGen hN β D h p q t F| ≤ 10 * β ^ 2 * B := hderiv.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn_coef (sq_nonneg β)) hB0)
      _ = 120 * (β ^ 2 * (S : ℝ) ^ 4) * M + 20 * (β ^ 2 * (S : ℝ) ^ 4) * E := by dsimp [B]; ring
      _ ≤ (1 / 2) * M + 20 * (β ^ 2 * (S : ℝ) ^ 4) * E :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hM_nn) le_rfl
  · refine (abs_nuT_le_nuT_abs _ _ _ _ _ _ _ _).trans ?_
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have h2k_sub : 0 ≤ 2 * (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith
    let Δ : ∀ u v : Fin m, (Fin m → Config N S) → ℝ :=
      fun u v σ ↦ overlap u v σ - targetOverlap S β D h u v
    have hminus_pow : ∀ (u v : Fin m) (σ : Fin m → Config N S),
        (overlapMinus hN u v σ - targetOverlap S β D h u v) ^ (2 * k) ≤ 3 * Δ u v σ ^ (2 * k) + E :=
      fun u v σ ↦ by
        have h1 : (overlapMinus hN u v σ - targetOverlap S β D h u v) ^ (2 * k) ≤
            (|Δ u v σ| + (S : ℝ) ^ 2 / (N : ℝ)) ^ (2 * k) := by
          rw [pow_mul, ← sq_abs (overlapMinus hN u v σ - targetOverlap S β D h u v), ← pow_mul]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_overlapMinus_sub_le hN β D h u v σ) (2 * k)
        have h2 := add_pow_le_three_mul (abs_nonneg (Δ u v σ))
          (by positivity : 0 ≤ (S : ℝ) ^ 2 / (N : ℝ)) (m := 2 * k) (by omega)
        push_cast at h2
        rw [show |Δ u v σ| ^ (2 * k) = Δ u v σ ^ (2 * k) by rw [pow_mul, pow_mul, sq_abs]] at h2
        exact h1.trans h2
    have hpw : ∀ σ : Fin m → Config N S,
        |lastSpinProd hN a b σ * (overlapMinus hN a b σ - targetOverlap S β D h a b) * F (σ ∘ e)| ≤
        2 * (S : ℝ) ^ 4 * ((1 / (2 * k : ℝ)) * (3 * Δ a b σ ^ (2 * k) + E) +
          (((2 * k : ℝ) - 1) / (2 * k : ℝ)) * (3 * Δ (e l) (e l') σ ^ (2 * k) + E)) := fun σ ↦ by
      rw [show F (σ ∘ e) = (lastSpinProd hN (e l) (e l') σ - targetOverlap S β D h (e l) (e l')) *
            (overlapMinus hN (e l) (e l') σ - targetOverlap S β D h (e l) (e l')) ^ (2 * k - 1) by
        rw [targetOverlap_comp_emb]
        simp [F, Q, lastSpinProd_def, lastSpin_def, overlapMinus_def, overlap_def]]
      have hcoeff : |lastSpinProd hN a b σ| *
          |lastSpinProd hN (e l) (e l') σ - targetOverlap S β D h (e l) (e l')| ≤ 2 * (S : ℝ) ^ 4 :=
        (mul_le_mul (abs_lastSpinProd_le hN a b σ)
          (abs_lastSpinProd_sub_targetOverlap_le hN β D h (e l) (e l') σ)
          (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
      set d1 := overlapMinus hN a b σ - targetOverlap S β D h a b
      set d2 := overlapMinus hN (e l) (e l') σ - targetOverlap S β D h (e l) (e l')
      have hy := young_nat_pow (abs_nonneg d1) (abs_nonneg d2) (r := 2 * k) (by omega)
      push_cast at hy
      rw [show |d1| ^ (2 * k) = d1 ^ (2 * k) by rw [pow_mul, pow_mul, sq_abs],
        show |d2| ^ (2 * k) = d2 ^ (2 * k) by rw [pow_mul, pow_mul, sq_abs]] at hy
      have hprod := hy.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hminus_pow a b σ) (by positivity))
        (mul_le_mul_of_nonneg_left (hminus_pow (e l) (e l') σ) (div_nonneg h2k_sub h2k_pos.le)))
      exact (show |lastSpinProd hN a b σ * d1 *
            ((lastSpinProd hN (e l) (e l') σ - targetOverlap S β D h (e l) (e l')) *
              d2 ^ (2 * k - 1))| =
          (|lastSpinProd hN a b σ| *
              |lastSpinProd hN (e l) (e l') σ - targetOverlap S β D h (e l) (e l')|) *
            (|d1| * |d2| ^ (2 * k - 1)) by simp only [abs_mul, abs_pow]; ring).trans_le
        (mul_le_mul hcoeff hprod (by positivity) (by positivity))
    have hmono := nuT_mono hN β D h p q t hpw
    simp only [nuT_const_mul, nuT_add, nuT_const] at hmono
    have hb1 := nuT_overlap_sub_pow_le_two_mul_max hN D h t hβ0 hβ ht.1.le ht.2.le a b k
    have hb2 := nuT_overlap_sub_pow_le_two_mul_max hN D h t hβ0 hβ ht.1.le ht.2.le (e l) (e l') k
    have hsum : (1 / (2 * k : ℝ)) * (3 * nuT hN β D h p q t (fun σ ↦ Δ a b σ ^ (2 * k)) + E) +
        (((2 * k : ℝ) - 1) / (2 * k : ℝ)) *
          (3 * nuT hN β D h p q t (fun σ ↦ Δ (e l) (e l') σ ^ (2 * k)) + E) ≤ 6 * M + E :=
      (add_le_add
        (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hb1 (by norm_num : (0 : ℝ) ≤ 3)) le_rfl)
          (by positivity : 0 ≤ 1 / (2 * (k : ℝ))))
        (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hb2 (by norm_num : (0 : ℝ) ≤ 3)) le_rfl)
          (div_nonneg h2k_sub h2k_pos.le))).trans_eq (by field_simp [h2k_pos.ne']; ring)
    exact hmono.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by
      dsimp [B]; ring))

/-! ### 3. Second-Moment Concentration (`prop_ac21`) -/

/-- High-temperature second-moment concentration for every pair of replicas `(k, l)`
(`\label{prop:ac21}` repaired to $16\mathcal{S}^4 / N$). -/
theorem nu_overlap_sub_targetOverlap_sq_le {N S n : ℕ} (hN : 1 ≤ N) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (k l : Fin n) :
    nu (N := N) (S := S) β D h
        (fun σ : Fin n → Config N S ↦ (overlap k l σ - targetOverlap S β D h k l) ^ 2) ≤
      16 * (S : ℝ) ^ 4 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hbd := beta_sq_mul_S_pow_four_lt S hβ0 hβ
  let M₂ := max
    (nu (N := N) (S := S) (n := 2) β D h (fun σ ↦ (overlap 0 1 σ - fixedPointQ S β D h) ^ 2))
    (nu (N := N) (S := S) (n := 1) β D h (fun σ ↦ (overlap 0 0 σ - fixedPointP S β D h) ^ 2))
  have hstep : ∀ {m : ℕ}, m ≤ 2 → ∀ a b : Fin m,
      nu (N := N) (S := S) β D h
        (fun σ : Fin m → Config N S ↦ (overlap a b σ - targetOverlap S β D h a b) ^ 2) ≤
      3 * ((S : ℝ) ^ 4 / (N : ℝ)) + (1 / 2) * M₂ := fun {m} hm a b ↦ by
    set Q := targetOverlap S β D h a b
    have hsplit :
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦ (overlap a b σ - Q) ^ 2) =
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          (lastSpinProd hN a b σ - Q) * (lastSpinProd hN a b σ / N)) +
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          (lastSpinProd hN a b σ - Q) * (overlapMinus hN a b σ - Q)) := by
      rw [show (fun σ : Fin m → Config N S ↦ (overlap a b σ - Q) ^ 2) =
          fun σ ↦ (overlap a b σ - Q) * (overlap a b σ - Q) by ext σ; ring,
        nu_overlap_sub_mul_eq_lastSpinProd_sub_mul hN β D h Q a b (fun _ _ ↦ by simp), ← nu_add]
      exact congrArg (nu β D h) (funext fun σ ↦ by rw [overlapMinus_def]; ring)
    have hfirst : nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
        (lastSpinProd hN a b σ - Q) * (lastSpinProd hN a b σ / N)) ≤ 2 * ((S : ℝ) ^ 4 / (N : ℝ)) :=
      (le_abs_self _).trans (abs_nu_le_of_bdd β D h fun σ ↦ by
        rw [abs_mul, abs_div, abs_of_pos hN_pos]
        exact (mul_le_mul (abs_lastSpinProd_sub_targetOverlap_le hN β D h a b σ)
          (div_le_div_of_nonneg_right (abs_lastSpinProd_le hN a b σ) hN_pos.le)
          (by positivity) (by positivity)).trans_eq (by ring))
    have hcav := (le_abs_self _).trans (cavity_moment_bound_raw hN hm le_rfl D h hβ0 hβ a b)
    simp only [Nat.cast_one, mul_one, show 2 - 1 = 1 by rfl, pow_one] at hcav
    have hNsq : (S : ℝ) ^ 4 / (N : ℝ) ^ 2 ≤ (S : ℝ) ^ 4 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN_pos]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have herr : 20 * (β ^ 2 * (S : ℝ) ^ 4) * ((2 + 1) * ((S : ℝ) ^ 2 / (N : ℝ)) ^ 2) ≤
        (S : ℝ) ^ 4 / (N : ℝ) := by
      rw [div_pow, show ((S : ℝ) ^ 2) ^ 2 = (S : ℝ) ^ 4 by ring]
      exact ((show 20 * (β ^ 2 * (S : ℝ) ^ 4) * ((2 + 1) * ((S : ℝ) ^ 4 / (N : ℝ) ^ 2)) =
        (60 * (β ^ 2 * (S : ℝ) ^ 4)) * ((S : ℝ) ^ 4 / (N : ℝ) ^ 2) by ring).trans_le
        (mul_le_mul_of_nonneg_right (show 60 * (β ^ 2 * (S : ℝ) ^ 4) ≤ 1 by linarith)
          (by positivity))).trans (by rw [one_mul]; exact hNsq)
    linarith
  have h01 := hstep (m := 2) le_rfl 0 1; have h00 := hstep (m := 1) (by omega) 0 0
  have hne : (0 : Fin 2) ≠ 1 := by decide
  simp only [targetOverlap_of_ne S β D h hne, targetOverlap_self] at h01 h00
  have hM₂_16 : M₂ ≤ 16 * (S : ℝ) ^ 4 / (N : ℝ) := by
    have hmax := max_le h01 h00; have hnn : 0 ≤ (S : ℝ) ^ 4 / (N : ℝ) := by positivity
    rw [mul_div_assoc]; linarith
  rw [nu_overlap_sub_pow_eq_canonical hN]; split_ifs
  · exact (le_max_right _ _).trans hM₂_16
  · exact (le_max_left _ _).trans hM₂_16

/-- Explicit fixed-point form of `\label{prop:ac21}` (repaired with $16\mathcal{S}^4 / N$ for both
overlap and self-overlap) valid for all `0 ≤ β < betaTilde S` and arbitrary `D, h : ℝ`. -/
theorem prop_ac21_explicit {N S : ℕ} (hN : 1 ≤ N) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    nu (N := N) (S := S) (n := 2) β D h
        (fun σ ↦ (overlap 0 1 σ - fixedPointQ S β D h) ^ 2) ≤ 16 * (S : ℝ) ^ 4 / (N : ℝ) ∧
    nu (N := N) (S := S) (n := 1) β D h
        (fun σ ↦ (overlap 0 0 σ - fixedPointP S β D h) ^ 2) ≤ 16 * (S : ℝ) ^ 4 / (N : ℝ) :=
  ⟨by have hne : (0 : Fin 2) ≠ 1 := by decide
      simpa [targetOverlap_of_ne S β D h hne] using
        nu_overlap_sub_targetOverlap_sq_le (N := N) (S := S) (n := 2) hN D h hβ0 hβ 0 1,
   by simpa [targetOverlap_self] using
        nu_overlap_sub_targetOverlap_sq_le (N := N) (S := S) (n := 1) hN D h hβ0 hβ 0 0⟩

/-- High-temperature overlap and self-overlap concentration (`\label{prop:ac21}`, repaired with
$16\mathcal{S}^4 / N$): there exists $\tilde{\beta} > 0$ such that for all
$\beta \in [0, \tilde{\beta})$, $h \ge 0$, and $D \in \mathbb{R}$, the replica-symmetric
fixed-point equations admit a unique solution $(p, q)$ satisfying both $O(1/N)$ second-moment
bounds for all $N \ge 1$. -/
theorem prop_ac21 (S : ℕ) :
    ∃ β_tilde > 0, ∀ β ∈ Set.Ico 0 β_tilde, ∀ h ≥ 0, ∀ D : ℝ,
      ∃! pq : ℝ × ℝ, rsMap S β D h pq = pq ∧
        ∀ N : ℕ, 1 ≤ N →
          nu (N := N) (S := S) (n := 2) β D h (fun σ ↦ (overlap 0 1 σ - pq.2) ^ 2) ≤
            16 * (S : ℝ) ^ 4 / (N : ℝ) ∧
          nu (N := N) (S := S) (n := 1) β D h (fun σ ↦ (overlap 0 0 σ - pq.1) ^ 2) ≤
            16 * (S : ℝ) ^ 4 / (N : ℝ) :=
  ⟨betaTilde S, betaTilde_pos S, fun β hβ h _hh D ↦
    ⟨(fixedPointP S β D h, fixedPointQ S β D h),
      ⟨rsMap_fixedPoint S D h hβ.1 hβ.2, fun _ hN ↦ prop_ac21_explicit hN D h hβ.1 hβ.2⟩,
      fun _ hpq ↦ eq_fixedPoint_of_rsMap_eq S D h hβ.1 hβ.2 hpq.1⟩⟩

/-! ### 4. Higher-Order Moment Bounds (`lem_moment_bound` & `cor_moment_bound`) -/

/-- Explicit spin-dependent constant $C(\mathcal{S}) = 512 (\mathcal{S} + 1)^4$ in the higher-order
centered overlap moment bound. -/
def momentBoundConst (S : ℕ) : ℝ := 512 * ((S : ℝ) + 1) ^ 4

theorem momentBoundConst_def (S : ℕ) : momentBoundConst S = 512 * ((S : ℝ) + 1) ^ 4 := by rfl

theorem momentBoundConst_pos (S : ℕ) : 0 < momentBoundConst S := by
  rw [momentBoundConst_def]; positivity

private lemma momentBoundConst_ge (S : ℕ) : 512 * (S : ℝ) ^ 4 ≤ momentBoundConst S := by
  have h4 : (S : ℝ) ^ 4 ≤ ((S : ℝ) + 1) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg S) (le_of_lt (lt_add_one _)) 4
  rw [momentBoundConst_def]; linarith

private lemma moment_bound_rem_le {N S n k : ℕ} (hN : 1 ≤ N) (hk2 : 2 ≤ k) (hkN : k < N)
    (β D h : ℝ) (l l' : Fin n)
    (hprev : nu (N := N) (S := S) β D h
        (fun σ : Fin n → Config N S ↦
          (overlap l l' σ - targetOverlap S β D h l l') ^ (2 * (k - 1))) ≤
      (momentBoundConst S * (k : ℝ) / (N : ℝ)) ^ (k - 1)) :
    nu (N := N) (S := S) β D h (fun σ : Fin n → Config N S ↦
      (lastSpinProd hN l l' σ - targetOverlap S β D h l l') *
        ((overlap l l' σ - targetOverlap S β D h l l') ^ (2 * k - 1) -
          (overlapMinus hN l l' σ - targetOverlap S β D h l l') ^ (2 * k - 1))) ≤
      (1 / 32) * (momentBoundConst S * (k : ℝ) / (N : ℝ)) ^ k := by
  set C := momentBoundConst S; set Q := targetOverlap S β D h l l'
  have hC_pos : 0 < C := momentBoundConst_pos S; have hC_ge := momentBoundConst_ge S
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_lt_N : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hkN
  refine (le_abs_self _).trans ((abs_nu_le_nu_abs _ _ _ _).trans ?_)
  have hpw : ∀ σ : Fin n → Config N S,
      |(lastSpinProd hN l l' σ - Q) *
        ((overlap l l' σ - Q) ^ (2 * k - 1) - (overlapMinus hN l l' σ - Q) ^ (2 * k - 1))| ≤
      12 * (S : ℝ) ^ 4 * ((k : ℝ) / (N : ℝ)) * (overlap l l' σ - Q) ^ (2 * (k - 1)) +
        4 * (k : ℝ) * (2 * (k : ℝ)) ^ (2 * k - 3) * (S : ℝ) ^ 4 *
          ((S : ℝ) ^ 2 / (N : ℝ)) ^ (2 * k - 2) / (N : ℝ) := fun σ ↦ by
    rw [abs_mul]
    have hdiff : |(overlap l l' σ - Q) - (overlapMinus hN l l' σ - Q)| ≤ (S : ℝ) ^ 2 / (N : ℝ) := by
      rw [show (overlap l l' σ - Q) - (overlapMinus hN l l' σ - Q) =
          lastSpinProd hN l l' σ / (N : ℝ) by rw [overlapMinus_def]; ring, abs_div,
        abs_of_pos hN_pos]
      exact div_le_div_of_nonneg_right (abs_lastSpinProd_le hN l l' σ) hN_pos.le
    have h2 := abs_pow_sub_pow_le (overlap l l' σ - Q) (overlapMinus hN l l' σ - Q)
      (r := 2 * k - 1) (by omega)
    rw [show (2 * k - 1) - 1 = 2 * k - 2 by omega] at h2
    have hpow_add := add_pow_le_three_mul (abs_nonneg (overlap l l' σ - Q))
      (by positivity : 0 ≤ (S : ℝ) ^ 2 / (N : ℝ)) (m := 2 * k - 2) (by omega)
    rw [show |overlap l l' σ - Q| ^ (2 * k - 2) = (overlap l l' σ - Q) ^ (2 * (k - 1)) by
      rw [show 2 * k - 2 = 2 * (k - 1) by omega, pow_mul, pow_mul, sq_abs]] at hpow_add
    have hbase : (((2 * k - 2 : ℕ) : ℝ) + 1) ^ ((2 * k - 2) - 1) ≤ (2 * (k : ℝ)) ^ (2 * k - 3) := by
      rw [show (2 * k - 2) - 1 = 2 * k - 3 by omega]
      exact pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (by omega : 2 * k - 2 + 1 ≤ 2 * k)) _
    have h2' := h2.trans (mul_le_mul
      (mul_le_mul (show ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) by exact_mod_cast Nat.sub_le (2 * k) 1)
        hdiff (abs_nonneg _) (by positivity))
      ((pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hdiff) _).trans
        (hpow_add.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hbase (by positivity)))))
      (by positivity) (by positivity))
    exact (mul_le_mul (abs_lastSpinProd_sub_targetOverlap_le hN β D h l l' σ) h2'
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hnu := nu_mono β D h hpw; rw [nu_add, nu_const_mul, nu_const] at hnu
  have hterm1 : 12 * (S : ℝ) ^ 4 * ((k : ℝ) / (N : ℝ)) *
      nu (N := N) (S := S) β D h
        (fun σ : Fin n → Config N S ↦ (overlap l l' σ - Q) ^ (2 * (k - 1))) ≤
      (3 / 128) * (C * (k : ℝ) / (N : ℝ)) ^ k := calc
    _ ≤ 12 * (S : ℝ) ^ 4 * ((k : ℝ) / (N : ℝ)) * (C * (k : ℝ) / (N : ℝ)) ^ (k - 1) :=
        mul_le_mul_of_nonneg_left hprev (by positivity)
    _ = (12 * (S : ℝ) ^ 4 / C) * (C * (k : ℝ) / (N : ℝ)) ^ k := by
        rw [show (C * (k : ℝ) / (N : ℝ)) ^ k = (C * (k : ℝ) / (N : ℝ)) ^ (k - 1) *
          (C * (k : ℝ) / (N : ℝ)) by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
        field_simp [hC_pos.ne', hN_pos.ne']
    _ ≤ (3 / 128) * (C * (k : ℝ) / (N : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ hC_pos]; linarith) (by positivity)
  have hterm2 : 4 * (k : ℝ) * (2 * (k : ℝ)) ^ (2 * k - 3) * (S : ℝ) ^ 4 *
      ((S : ℝ) ^ 2 / (N : ℝ)) ^ (2 * k - 2) / (N : ℝ) ≤
      (1 / 128) * (C * (k : ℝ) / (N : ℝ)) ^ k := by
    have hnum : 4 * (k : ℝ) * (2 * (k : ℝ)) ^ (2 * k - 3) ≤ 4 ^ k * (k : ℝ) ^ (2 * k - 2) := by
      rw [mul_pow, show 4 * (k : ℝ) * (2 ^ (2 * k - 3) * (k : ℝ) ^ (2 * k - 3)) =
        (4 * 2 ^ (2 * k - 3)) * ((k : ℝ) ^ (2 * k - 3) * (k : ℝ)) by ring,
        ← pow_succ, show 2 * k - 3 + 1 = 2 * k - 2 by omega]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hSpow : (S : ℝ) ^ 4 * ((S : ℝ) ^ 2) ^ (2 * k - 2) = ((S : ℝ) ^ 4) ^ k := by
      rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; omega
    have hNpow : (N : ℝ) ^ (2 * k - 2) * (N : ℝ) = (N : ℝ) ^ (2 * k - 1) := by
      rw [← pow_succ]; congr 1; omega
    have hden : (N : ℝ) ^ k * (k : ℝ) ^ (k - 1) ≤ (N : ℝ) ^ (2 * k - 1) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk_pos.le hk_lt_N.le _) (by positivity)).trans_eq
        (by rw [← pow_add]; congr 1; omega)
    have hfrac : (k : ℝ) ^ (2 * k - 2) / (N : ℝ) ^ (2 * k - 1) ≤ ((k : ℝ) / (N : ℝ)) ^ k := calc
      _ ≤ (k : ℝ) ^ (2 * k - 2) / ((N : ℝ) ^ k * (k : ℝ) ^ (k - 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (k : ℝ) ^ (k - 1) / (N : ℝ) ^ k := by
        rw [show (k : ℝ) ^ (2 * k - 2) = (k : ℝ) ^ (k - 1) * (k : ℝ) ^ (k - 1) by
          rw [← pow_add]; congr 1; omega]; field_simp [hk_pos.ne', hN_pos.ne']
      _ ≤ (k : ℝ) ^ k / (N : ℝ) ^ k :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega))
          (Nat.sub_le k 1)) (by positivity)
      _ = ((k : ℝ) / (N : ℝ)) ^ k := (div_pow _ _ _).symm
    have hratio : (4 * (S : ℝ) ^ 4 / C) ^ k ≤ 1 / 128 := by
      have h1 : 4 * (S : ℝ) ^ 4 / C ≤ 1 / 128 := by rw [div_le_iff₀ hC_pos]; linarith
      exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by omega)).trans h1
    calc
      _ = (4 * (k : ℝ) * (2 * (k : ℝ)) ^ (2 * k - 3)) *
            (((S : ℝ) ^ 4) ^ k / (N : ℝ) ^ (2 * k - 1)) := by
          rw [div_pow, ← hSpow, ← hNpow]; ring
      _ ≤ (4 ^ k * (k : ℝ) ^ (2 * k - 2)) * (((S : ℝ) ^ 4) ^ k / (N : ℝ) ^ (2 * k - 1)) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = 4 ^ k * ((S : ℝ) ^ 4) ^ k * ((k : ℝ) ^ (2 * k - 2) / (N : ℝ) ^ (2 * k - 1)) := by ring
      _ ≤ 4 ^ k * ((S : ℝ) ^ 4) ^ k * ((k : ℝ) / (N : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (4 * (S : ℝ) ^ 4 / C) ^ k * (C * (k : ℝ) / (N : ℝ)) ^ k := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; field_simp [hC_pos.ne', hN_pos.ne']
      _ ≤ (1 / 128) * (C * (k : ℝ) / (N : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
  linarith

/-- Explicit uniform higher-order centered overlap moment bound (`\label{lem:moment bound}`):
for `0 ≤ β < betaTilde S`, all `D, h : ℝ`, `1 ≤ N`, `1 ≤ k`, and any replica pair `(l, l')`,
$\nu((R_{l, l'} - Q_{l, l'})^{2k}) \le (C(\mathcal{S}) k / N)^k$ with
$C(\mathcal{S}) = 512(\mathcal{S} + 1)^4$. -/
theorem lem_moment_bound_explicit {N S n k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (l l' : Fin n) :
    nu (N := N) (S := S) β D h
        (fun σ : Fin n → Config N S ↦ (overlap l l' σ - targetOverlap S β D h l l') ^ (2 * k)) ≤
      (momentBoundConst S * (k : ℝ) / (N : ℝ)) ^ k := by
  set C := momentBoundConst S; have hC_pos : 0 < C := momentBoundConst_pos S
  have hC_ge := momentBoundConst_ge S; have hbd := beta_sq_mul_S_pow_four_lt S hβ0 hβ
  have hS4_nn : 0 ≤ (S : ℝ) ^ 4 := by positivity
  let M : ℕ → ℝ := fun j ↦ max
    (nu (N := N) (S := S) (n := 2) β D h (fun σ ↦ (overlap 0 1 σ - fixedPointQ S β D h) ^ (2 * j)))
    (nu (N := N) (S := S) (n := 1) β D h (fun σ ↦ (overlap 0 0 σ - fixedPointP S β D h) ^ (2 * j)))
  have hmax : ∀ j : ℕ, 1 ≤ j → M j ≤ (C * (j : ℝ) / (N : ℝ)) ^ j := by
    intro j; induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj1; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      by_cases hNj : N ≤ j
      · have hbase : 4 * (S : ℝ) ^ 4 ≤ C * (j : ℝ) / (N : ℝ) := by
          rw [mul_div_assoc]
          exact (show 4 * (S : ℝ) ^ 4 ≤ C * 1 by linarith).trans
            (mul_le_mul_of_nonneg_left (by rw [le_div_iff₀ hN_pos, one_mul]; exact_mod_cast hNj)
              hC_pos.le)
        have htriv : ∀ {m : ℕ} (a b : Fin m),
            nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
              (overlap a b σ - targetOverlap S β D h a b) ^ (2 * j)) ≤
              (C * (j : ℝ) / (N : ℝ)) ^ j :=
          fun a b ↦ (le_abs_self _).trans (abs_nu_le_of_bdd β D h fun σ ↦ by
            rw [abs_pow, pow_mul]; refine pow_le_pow_left₀ (by positivity) ?_ j
            have habs : |overlap a b σ - targetOverlap S β D h a b| ≤ 2 * (S : ℝ) ^ 2 := by
              have := abs_overlap_le a b σ; have := abs_targetOverlap_le S β D h a b
              linarith [abs_sub (overlap a b σ) (targetOverlap S β D h a b)]
            exact ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)).trans hbase)
        refine max_le ?_ ?_
        · have hne : (0 : Fin 2) ≠ 1 := by decide
          simpa [targetOverlap_of_ne S β D h hne] using htriv (m := 2) 0 1
        · simpa [targetOverlap_self] using htriv (m := 1) 0 0
      · push Not at hNj; rcases eq_or_lt_of_le hj1 with rfl | hj2
        · have hac := prop_ac21_explicit (N := N) (S := S) hN D h hβ0 hβ
          have h1 : 16 * (S : ℝ) ^ 4 / (N : ℝ) ≤ (C * (1 : ℕ) / (N : ℝ)) ^ 1 := by
            simp only [Nat.cast_one, mul_one, pow_one]
            exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
          exact max_le (hac.1.trans h1) (hac.2.trans h1)
        · have hih := ih (j - 1) (by omega) (by omega)
          have hE : ((2 * j : ℝ) + 1) ^ (2 * j - 1) * ((S : ℝ) ^ 2 / (N : ℝ)) ^ (2 * j) ≤
              (1 / 32) * (C * (j : ℝ) / (N : ℝ)) ^ j := by
            have hj2' : (2 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj2
            have hj_lt_N : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hNj
            have h3j : ((2 * j : ℝ) + 1) ^ (2 * j - 1) ≤ (3 * (j : ℝ)) ^ (2 * j) :=
              (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
                (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))
            have hpow_le : ((j : ℝ) / (N : ℝ)) ^ (2 * j) ≤ ((j : ℝ) / (N : ℝ)) ^ j := by
              rw [two_mul, pow_add]
              exact mul_le_of_le_one_right (by positivity)
                (pow_le_one₀ (by positivity) (div_le_one_of_le₀ hj_lt_N.le hN_pos.le))
            have hratio : (9 * (S : ℝ) ^ 4 / C) ^ j ≤ 1 / 32 := by
              have h1 : 9 * (S : ℝ) ^ 4 / C ≤ 1 / 32 := by rw [div_le_iff₀ hC_pos]; linarith
              exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by omega)).trans h1
            calc
              _ ≤ (3 * (j : ℝ)) ^ (2 * j) * ((S : ℝ) ^ 2 / (N : ℝ)) ^ (2 * j) :=
                mul_le_mul_of_nonneg_right h3j (by positivity)
              _ = (9 * (S : ℝ) ^ 4) ^ j * ((j : ℝ) / (N : ℝ)) ^ (2 * j) := by
                rw [mul_pow, div_pow, pow_mul, pow_mul, pow_mul, div_pow]; norm_num; ring
              _ ≤ (9 * (S : ℝ) ^ 4) ^ j * ((j : ℝ) / (N : ℝ)) ^ j :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
              _ = (9 * (S : ℝ) ^ 4 / C) ^ j * (C * (j : ℝ) / (N : ℝ)) ^ j := by
                rw [← mul_pow, ← mul_pow]; congr 1; field_simp [hC_pos.ne', hN_pos.ne']
              _ ≤ (1 / 32) * (C * (j : ℝ) / (N : ℝ)) ^ j :=
                mul_le_mul_of_nonneg_right hratio (by positivity)
          have hstep : ∀ {m : ℕ}, m ≤ 2 → ∀ a b : Fin m,
              nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
                (overlap a b σ - targetOverlap S β D h a b) ^ (2 * j)) ≤
              (1 / 2) * M j + (1 / 16) * (C * (j : ℝ) / (N : ℝ)) ^ j := fun {m} hm a b ↦ by
            set Q := targetOverlap S β D h a b
            have hsplit : nu (N := N) (S := S) β D h
                (fun σ : Fin m → Config N S ↦ (overlap a b σ - Q) ^ (2 * j)) =
                nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
                  (lastSpinProd hN a b σ - Q) * (overlapMinus hN a b σ - Q) ^ (2 * j - 1)) +
                nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
                  (lastSpinProd hN a b σ - Q) * ((overlap a b σ - Q) ^ (2 * j - 1) -
                    (overlapMinus hN a b σ - Q) ^ (2 * j - 1))) := by
              rw [show (fun σ : Fin m → Config N S ↦ (overlap a b σ - Q) ^ (2 * j)) =
                  fun σ ↦ (overlap a b σ - Q) * (overlap a b σ - Q) ^ (2 * j - 1) by
                  ext σ; rw [← pow_succ', show 2 * j - 1 + 1 = 2 * j by omega],
                nu_overlap_sub_mul_eq_lastSpinProd_sub_mul hN β D h Q a b (fun _ _ ↦ by simp),
                ← nu_add]
              exact congrArg (nu β D h) (funext fun σ ↦ by ring)
            have hprev : nu (N := N) (S := S) β D h
                (fun σ : Fin m → Config N S ↦ (overlap a b σ - Q) ^ (2 * (j - 1))) ≤
                (C * (j : ℝ) / (N : ℝ)) ^ (j - 1) := by
              have hre : nu (N := N) (S := S) β D h
                  (fun σ : Fin m → Config N S ↦ (overlap a b σ - Q) ^ (2 * (j - 1))) ≤
                  (C * ((j - 1 : ℕ) : ℝ) / (N : ℝ)) ^ (j - 1) := by
                rw [nu_overlap_sub_pow_eq_canonical hN]; split_ifs
                · exact (le_max_right _ _).trans hih
                · exact (le_max_left _ _).trans hih
              exact hre.trans (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (by exact_mod_cast Nat.sub_le j 1) hC_pos.le) hN_pos.le) _)
            have hr := moment_bound_rem_le hN hj2 hNj β D h a b hprev
            have hc := (le_abs_self _).trans (cavity_moment_bound_raw hN hm hj1 D h hβ0 hβ a b)
            have hcE : 20 * (β ^ 2 * (S : ℝ) ^ 4) *
                (((2 * j : ℝ) + 1) ^ (2 * j - 1) * ((S : ℝ) ^ 2 / (N : ℝ)) ^ (2 * j)) ≤
                (1 / 32) * (C * (j : ℝ) / (N : ℝ)) ^ j :=
              (mul_le_mul_of_nonneg_right (show 20 * (β ^ 2 * (S : ℝ) ^ 4) ≤ 1 by linarith)
                (by positivity)).trans (by rw [one_mul]; exact hE)
            linarith
          have h01 := hstep (m := 2) le_rfl 0 1; have h00 := hstep (m := 1) (by omega) 0 0
          have hne : (0 : Fin 2) ≠ 1 := by decide
          simp only [targetOverlap_of_ne S β D h hne, targetOverlap_self] at h01 h00
          have hmax_le : M j ≤ (1 / 2) * M j + (1 / 16) * (C * (j : ℝ) / (N : ℝ)) ^ j :=
            max_le h01 h00
          have hpos : 0 ≤ (C * (j : ℝ) / (N : ℝ)) ^ j := by positivity
          linarith
  rw [nu_overlap_sub_pow_eq_canonical hN]; split_ifs
  · exact (le_max_right _ _).trans (hmax k hk)
  · exact (le_max_left _ _).trans (hmax k hk)

/-- Higher-order centered overlap moment bound (`\label{lem:moment bound}`): for
$0 \le \beta < \tilde{\beta}$, there exists $C > 0$ (independent of $N, k, n$) such that for all
$N \ge 1$, $k \ge 1$, and $l, l' \in [n]$,
$\nu((R_{l, l'} - Q_{l, l'})^{2k}) \le (C k / N)^k$. -/
theorem lem_moment_bound (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    ∃ C > 0, ∀ (N : ℕ), 1 ≤ N → ∀ (k : ℕ), 1 ≤ k → ∀ (n : ℕ) (l l' : Fin n),
      nu (N := N) (S := S) β D h
          (fun σ : Fin n → Config N S ↦ (overlap l l' σ - targetOverlap S β D h l l') ^ (2 * k)) ≤
        (C * (k : ℝ) / (N : ℝ)) ^ k :=
  ⟨momentBoundConst S, momentBoundConst_pos S, fun _ hN _ hk _ l l' ↦
    lem_moment_bound_explicit hN hk D h hβ0 hβ l l'⟩

/-- Uniform-in-$k$ higher-order moment bound for the truncated overlap $R^-_{l, l'} - Q_{l, l'}$
(repaired form of `\label{cor: moment bound}` with explicit constant $4 C(\mathcal{S})$). -/
theorem cor_moment_bound_uniform {N S n k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (l l' : Fin n) :
    nu (N := N) (S := S) β D h
        (fun σ : Fin n → Config N S ↦
          (overlapMinus hN l l' σ - targetOverlap S β D h l l') ^ (2 * k)) ≤
      (4 * momentBoundConst S * (k : ℝ) / (N : ℝ)) ^ k := by
  set C := momentBoundConst S; have hC_pos : 0 < C := momentBoundConst_pos S
  have hC_ge := momentBoundConst_ge S
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hS4_nn : 0 ≤ (S : ℝ) ^ 4 := by positivity
  have hpw : ∀ σ : Fin n → Config N S,
      (overlapMinus hN l l' σ - targetOverlap S β D h l l') ^ (2 * k) ≤
        (4 : ℝ) ^ k / 2 * ((overlap l l' σ - targetOverlap S β D h l l') ^ (2 * k) +
          ((S : ℝ) ^ 2 / (N : ℝ)) ^ (2 * k)) := fun σ ↦ by
    set d := overlap l l' σ - targetOverlap S β D h l l'
    have h1 : (overlapMinus hN l l' σ - targetOverlap S β D h l l') ^ (2 * k) ≤
        (|d| + (S : ℝ) ^ 2 / (N : ℝ)) ^ (2 * k) := by
      rw [pow_mul, ← sq_abs (overlapMinus hN l l' σ - targetOverlap S β D h l l'), ← pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_overlapMinus_sub_le hN β D h l l' σ) (2 * k)
    have hconv := (convexOn_pow (2 * k)).2 (show 0 ≤ 2 * |d| by positivity)
      (show 0 ≤ 2 * ((S : ℝ) ^ 2 / (N : ℝ)) by positivity)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    rw [show (1 / 2 : ℝ) * (2 * |d|) + (1 / 2 : ℝ) * (2 * ((S : ℝ) ^ 2 / (N : ℝ))) =
        |d| + (S : ℝ) ^ 2 / (N : ℝ) by ring] at hconv
    refine h1.trans (hconv.trans_eq ?_)
    rw [mul_pow, mul_pow, show (2 : ℝ) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num,
      show |d| ^ (2 * k) = d ^ (2 * k) by rw [pow_mul, pow_mul, sq_abs]]; ring
  have hnu := nu_mono β D h hpw; rw [nu_const_mul, nu_add, nu_const] at hnu
  have hm := lem_moment_bound_explicit hN hk D h hβ0 hβ l l'
  have hS : ((S : ℝ) ^ 2 / (N : ℝ)) ^ (2 * k) ≤ (C * (k : ℝ) / (N : ℝ)) ^ k := by
    rw [pow_mul]; refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [div_pow, show ((S : ℝ) ^ 2) ^ 2 = (S : ℝ) ^ 4 by ring,
      div_le_div_iff₀ (by positivity) hN_pos]
    exact (mul_le_mul_of_nonneg_right (by linarith) hN_pos.le).trans
      (mul_le_mul (le_mul_of_one_le_right hC_pos.le (Nat.one_le_cast.mpr hk))
        (by nlinarith) hN_pos.le (by positivity))
  calc
    _ ≤ (4 : ℝ) ^ k / 2 * ((C * (k : ℝ) / (N : ℝ)) ^ k + (C * (k : ℝ) / (N : ℝ)) ^ k) :=
        hnu.trans (mul_le_mul_of_nonneg_left (add_le_add hm hS) (by positivity))
    _ = (4 * C * (k : ℝ) / (N : ℝ)) ^ k := by
        rw [show (4 : ℝ) ^ k / 2 * ((C * (k : ℝ) / (N : ℝ)) ^ k + (C * (k : ℝ) / (N : ℝ)) ^ k) =
            (4 : ℝ) ^ k * (C * (k : ℝ) / (N : ℝ)) ^ k by ring, ← mul_pow]; congr 1; ring

/-- Fixed-$k$ truncated overlap moment bound (`\label{cor: moment bound}`): for each $k \ge 1$ and
$0 \le \beta < \tilde{\beta}$, there exists $C'_k > 0$ (independent of $N$ and $n$) such that
$\nu((R^-_{l, l'} - Q_{l, l'})^{2k}) \le (C'_k / N)^k$ for all $N \ge 1$ and $l, l' \in [n]$. -/
theorem cor_moment_bound (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C' > 0, ∀ (N : ℕ) (hN : 1 ≤ N) (n : ℕ) (l l' : Fin n),
      nu (N := N) (S := S) β D h
          (fun σ : Fin n → Config N S ↦
            (overlapMinus hN l l' σ - targetOverlap S β D h l l') ^ (2 * k)) ≤
        (C' / (N : ℝ)) ^ k := by
  have := momentBoundConst_pos S; have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨4 * momentBoundConst S * (k : ℝ), by positivity, fun _ hN _ l l' ↦
    cor_moment_bound_uniform hN hk D h hβ0 hβ l l'⟩

private lemma isOrderNO_nu_abs_pow_of_even {S n : ℕ} (β D h : ℝ)
    (g : ∀ N : ℕ, (Fin n → Config N S) → ℝ) (m : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (heven : 1 ≤ m → ∀ N : ℕ, 1 ≤ N →
      nu (N := N) (S := S) β D h (fun σ ↦ (g N σ) ^ (2 * m)) ≤ (c / (N : ℝ)) ^ m) :
    isOrderNO (m : ℝ) (fun N ↦ nu (N := N) (S := S) β D h (fun σ ↦ |g N σ| ^ m)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.cast_zero]; exact (isOrderNO_congr fun N _ ↦ by simp).mpr (isOrderNO_const 1)
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    refine ⟨Real.sqrt (c ^ m), Real.sqrt_nonneg _, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcs := abs_nu_le_sqrt_nu_sq (N := N) (S := S) β D h (fun σ ↦ |g N σ| ^ m)
    rw [show (fun σ : Fin n → Config N S ↦ (|g N σ| ^ m) ^ 2) = fun σ ↦ (g N σ) ^ (2 * m) by
      ext σ; rw [← pow_mul, mul_comm m 2, pow_mul, pow_mul, sq_abs]] at hcs
    refine hcs.trans ((Real.sqrt_le_sqrt (heven hm N hN)).trans_eq ?_)
    rw [div_pow, Real.sqrt_div (pow_nonneg hc m), div_eq_mul_inv]
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (N : ℝ) m, ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_neg hN_pos.le]; congr 1; ring

/-- Single-factor `isOrderNO` bound for the $m$-th absolute moment of a centered overlap
$|R_{l, l'} - Q_{l, l'}|^m$. -/
theorem isOrderNO_nu_abs_overlap_sub_pow {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (l l' : Fin n) (m : ℕ) :
    isOrderNO (m : ℝ) (fun N ↦ nu (N := N) (S := S) β D h
      (fun σ : Fin n → Config N S ↦ |overlap l l' σ - targetOverlap S β D h l l'| ^ m)) :=
  isOrderNO_nu_abs_pow_of_even β D h (fun _ σ ↦ overlap l l' σ - targetOverlap S β D h l l') m
    (momentBoundConst S * (m : ℝ)) (mul_nonneg (momentBoundConst_pos S).le (Nat.cast_nonneg m))
    (fun hm _ hN ↦ lem_moment_bound_explicit hN hm D h hβ0 hβ l l')

/-- Single-factor `isOrderNO` bound for the $m$-th absolute moment of a centered truncated overlap
$|R^-_{l, l'} - Q_{l, l'}|^m$. -/
theorem isOrderNO_nu_abs_overlapMinusSeq_sub_pow {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (l l' : Fin n) (m : ℕ) :
    isOrderNO (m : ℝ) (fun N ↦ nu (N := N) (S := S) β D h
      (fun σ : Fin n → Config N S ↦ |overlapMinusSeq l l' σ - targetOverlap S β D h l l'| ^ m)) :=
  isOrderNO_nu_abs_pow_of_even β D h
    (fun _ σ ↦ overlapMinusSeq l l' σ - targetOverlap S β D h l l') m
    (4 * momentBoundConst S * (m : ℝ)) (by have := (momentBoundConst_pos S).le; positivity)
    (fun hm _ hN ↦ by
      simp only [overlapMinusSeq_of_one_le hN]
      exact cor_moment_bound_uniform hN hm D h hβ0 hβ l l')

end Papers.arxiv_2312_15774
