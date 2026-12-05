module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Caravantes, J. Rafael Sendra, David
   Sevilla, Carlos Villarino, "Sufficient conditions for the surjectivity of radical curve
   parametrizations", arXiv:2303.00368, https://arxiv.org/abs/2303.00368, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.004. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00368.Tower
public import PaperLib.RingTheory.MvPolynomial.RealWeightInitial

/-!
# Recursive Weighted Degree and Top Homogeneous Component

This module equips `ℂ[t, Δ]` with the recursive weighted degree attached to a radical tower
`T : RadicalTower m` (`\label{def:grado}`):

- `RadicalTower.towerWeight`: assigns `deg(t) = 1` and recursively
  `deg(Δᵢ) = deg(gᵢ) / eᵢ`.
- `RadicalTower.towerDeg`: `realWeightedDeg T.towerWeight`, totalized to `-1` at `0` and
  nonnegative on all nonzero polynomials.
- `RadicalTower.topComp`: maximal-weight homogeneous component `C(f)` (`realWeightInitialForm`).
- `RadicalTower.scaleVars`: variable rescaling `v ↦ u v · v` with nonzero multipliers
  `u : TowerVar m → ℂ`, preserving both `towerDeg` and `topComp` via conjugation.

## Main declarations

* `Papers.«arxiv-2303.00368».RadicalTower.towerWeight`,
  `Papers.«arxiv-2303.00368».RadicalTower.towerWeight_t`,
  `Papers.«arxiv-2303.00368».RadicalTower.towerWeight_delta`,
  `Papers.«arxiv-2303.00368».RadicalTower.towerWeight_nonneg`.
* `Papers.«arxiv-2303.00368».RadicalTower.towerDeg`,
  `Papers.«arxiv-2303.00368».RadicalTower.towerDeg_liftTPoly`,
  `Papers.«arxiv-2303.00368».RadicalTower.towerDeg_X_delta_pow_eq`,
  `Papers.«arxiv-2303.00368».RadicalTower.towerDeg_E_eq`.
* `Papers.«arxiv-2303.00368».RadicalTower.topComp`,
  `Papers.«arxiv-2303.00368».RadicalTower.topComp_liftTPoly`,
  `Papers.«arxiv-2303.00368».RadicalTower.topComp_E_eq`.
* `Papers.«arxiv-2303.00368».RadicalTower.scaleVars`,
  `Papers.«arxiv-2303.00368».RadicalTower.towerDeg_scaleVars`,
  `Papers.«arxiv-2303.00368».RadicalTower.topComp_scaleVars`.

## Source correspondence

* Section 2 (`\label{sec:previos}`): Definition `\label{def:grado}` (`towerWeight`, `towerDeg`).
* Section 3 (`\label{sec-suff}`): degree invariance under conjugations (`scaleVars`,
  `towerDeg_scaleVars`), `deg(Δᵢ^{eᵢ}) = deg(gᵢ)` (`towerDeg_X_delta_pow_eq`).
* Section 4 (`\label{sec-hypo}`): highest-degree homogeneous component `C(f)` (`topComp`), used
  in `\label{thm-sus-guilty}` and `\label{lma:culpa_facil}`.

## Formalization notes

None in this module; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2303_00368

open MvPolynomial

public section

namespace RadicalTower

variable {m : ℕ} (T : RadicalTower m)

/-! ### 1. Recursive tower variable weights -/

private noncomputable def stageWeight : ℕ → TowerVar m → ℝ
  | 0 => TowerVar.elim 1 (fun _ ↦ 0)
  | k + 1 =>
    let prev := stageWeight k
    TowerVar.elim 1 fun j : Fin m ↦
      if j.1 = k then MvPolynomial.realWeightedDeg prev (T.g j) / (T.e j : ℝ) else prev (.delta j)

private lemma stageWeight_t (k : ℕ) : T.stageWeight k .t = 1 := by
  cases k <;> rfl

private lemma stageWeight_nonneg : ∀ (k : ℕ) (v : TowerVar m), 0 ≤ T.stageWeight k v
  | 0, v => by
    cases v with
    | t => norm_num [stageWeight]
    | delta _ => norm_num [stageWeight]
  | k + 1, v => by
    cases v with
    | t => simp [stageWeight]
    | delta j =>
      simp only [stageWeight, TowerVar.elim_delta]
      split_ifs with hjk
      · refine div_nonneg ?_ (Nat.cast_nonneg _)
        obtain ⟨d, hd⟩ := support_nonempty.mpr (T.g_ne_zero j)
        refine (MvPolynomial.le_realWeightedDeg (T.stageWeight k) hd).trans' ?_
        rw [Finsupp.weight_apply, Finsupp.sum]
        refine Finset.sum_nonneg fun w _ ↦ ?_
        rw [nsmul_eq_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (stageWeight_nonneg k w)
      · exact stageWeight_nonneg k (.delta j)

private lemma stageWeight_eq_of_lt {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {j : Fin m} (hjk : j.1 < k₁) :
    T.stageWeight k₂ (.delta j) = T.stageWeight k₁ (.delta j) := by
  induction hk with
  | refl => rfl
  | step hle ih =>
    rename_i k
    have hne : j.1 ≠ k := (lt_of_lt_of_le hjk hle).ne
    simp only [stageWeight, TowerVar.elim_delta, ite_eq_right hne]
    exact ih

private lemma realWeightedDeg_g_congr (i : Fin m) {w₁ w₂ : TowerVar m → ℝ}
    (ht : w₁ .t = w₂ .t) (hd : ∀ j : Fin m, j < i → w₁ (.delta j) = w₂ (.delta j)) :
    MvPolynomial.realWeightedDeg w₁ (T.g i) = MvPolynomial.realWeightedDeg w₂ (T.g i) := by
  have hwt : ∀ d ∈ (T.g i).support, Finsupp.weight w₁ d = Finsupp.weight w₂ d := by
    intro d hd_supp
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    cases v with
    | t => rw [ht]
    | delta j =>
      have hji : j < i := by
        by_contra! hij
        have h0 := Nat.eq_zero_of_le_zero ((degreeOf_le_iff.mp (T.g_vars i j hij).le) d hd_supp)
        exact Finsupp.mem_support_iff.mp hv h0
      rw [hd j hji]
  have hle (u₁ u₂ : TowerVar m → ℝ)
      (h : ∀ d ∈ (T.g i).support, Finsupp.weight u₁ d = Finsupp.weight u₂ d) :
      MvPolynomial.realWeightedDeg u₁ (T.g i) ≤ MvPolynomial.realWeightedDeg u₂ (T.g i) := by
    refine (MvPolynomial.realWeightedDeg_le_iff u₁ (T.g_ne_zero i)).2 fun d hds ↦ ?_
    rw [h d hds]
    exact MvPolynomial.le_realWeightedDeg u₂ hds
  exact le_antisymm (hle w₁ w₂ hwt) (hle w₂ w₁ fun d hds ↦ (hwt d hds).symm)

/-- Variable weights `towerWeight T : TowerVar m → ℝ` attached to `T` (`\label{def:grado}`):
`deg(t) = 1` and recursively `deg(Δᵢ) = deg(gᵢ) / eᵢ`. -/
noncomputable def towerWeight : TowerVar m → ℝ :=
  T.stageWeight m

@[simp]
theorem towerWeight_t : T.towerWeight .t = 1 :=
  T.stageWeight_t m

theorem towerWeight_nonneg (v : TowerVar m) : 0 ≤ T.towerWeight v :=
  T.stageWeight_nonneg m v

theorem towerWeight_delta (i : Fin m) :
    T.towerWeight (.delta i) =
      MvPolynomial.realWeightedDeg T.towerWeight (T.g i) / (T.e i : ℝ) := by
  change T.stageWeight m (.delta i) = _
  rw [T.stageWeight_eq_of_lt i.2 (Nat.lt_succ_self i.1)]
  simp only [stageWeight, TowerVar.elim_delta, ↓reduceIte]
  congr 1
  exact T.realWeightedDeg_g_congr i (by rw [T.stageWeight_t, T.towerWeight_t]) fun j hji ↦
    (T.stageWeight_eq_of_lt i.2.le hji).symm

/-! ### 2. Tower weighted degree and top homogeneous component -/

/-- Weighted degree `\deg(f)` on `ℂ[t, Δ]` attached to `T` (Definition `\label{def:grado}`),
totalized to `-1` at `0`. -/
@[expose]
noncomputable def towerDeg (f : MvPolynomial (TowerVar m) ℂ) : ℝ :=
  MvPolynomial.realWeightedDeg T.towerWeight f

theorem towerDeg_def (f : MvPolynomial (TowerVar m) ℂ) :
    T.towerDeg f = MvPolynomial.realWeightedDeg T.towerWeight f := rfl

/-- Maximal-weight homogeneous component `C(f)` of `f : ℂ[t, Δ]` under `T.towerWeight`. -/
@[expose]
noncomputable def topComp (f : MvPolynomial (TowerVar m) ℂ) : MvPolynomial (TowerVar m) ℂ :=
  MvPolynomial.realWeightInitialForm T.towerWeight f

theorem topComp_def (f : MvPolynomial (TowerVar m) ℂ) :
    T.topComp f = MvPolynomial.realWeightInitialForm T.towerWeight f := rfl

@[simp]
theorem towerDeg_zero : T.towerDeg 0 = -1 := by
  rw [towerDeg_def, MvPolynomial.realWeightedDeg_zero]

@[simp]
theorem towerDeg_neg (f : MvPolynomial (TowerVar m) ℂ) : T.towerDeg (-f) = T.towerDeg f := by
  rw [towerDeg_def, MvPolynomial.realWeightedDeg_neg, ← towerDeg_def]

theorem towerDeg_nonneg {f : MvPolynomial (TowerVar m) ℂ} (hf : f ≠ 0) : 0 ≤ T.towerDeg f := by
  obtain ⟨d, hd⟩ := support_nonempty.mpr hf
  refine (MvPolynomial.le_realWeightedDeg T.towerWeight hd).trans' ?_
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ ↦ by
    rw [nsmul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (T.towerWeight_nonneg v)

theorem towerDeg_ge_neg_one (f : MvPolynomial (TowerVar m) ℂ) : -1 ≤ T.towerDeg f := by
  by_cases hf : f = 0
  · rw [hf, T.towerDeg_zero]
  · exact le_trans (by norm_num) (T.towerDeg_nonneg hf)

theorem towerDeg_lt_zero_iff {f : MvPolynomial (TowerVar m) ℂ} : T.towerDeg f < 0 ↔ f = 0 := by
  constructor
  · intro h
    by_contra hf
    exact h.not_ge (T.towerDeg_nonneg hf)
  · rintro rfl
    rw [T.towerDeg_zero]
    norm_num

theorem weight_le_towerDeg {f : MvPolynomial (TowerVar m) ℂ} {d : TowerVar m →₀ ℕ}
    (hd : d ∈ f.support) : Finsupp.weight T.towerWeight d ≤ T.towerDeg f :=
  MvPolynomial.le_realWeightedDeg T.towerWeight hd

theorem exists_mem_support_weight_eq_towerDeg {f : MvPolynomial (TowerVar m) ℂ} (hf : f ≠ 0) :
    ∃ d ∈ f.support, Finsupp.weight T.towerWeight d = T.towerDeg f :=
  MvPolynomial.exists_mem_support_weight_eq_realWeightedDeg T.towerWeight hf

theorem towerDeg_le_iff {f : MvPolynomial (TowerVar m) ℂ} (hf : f ≠ 0) {r : ℝ} :
    T.towerDeg f ≤ r ↔ ∀ d ∈ f.support, Finsupp.weight T.towerWeight d ≤ r :=
  MvPolynomial.realWeightedDeg_le_iff T.towerWeight hf

theorem towerDeg_lt_iff {f : MvPolynomial (TowerVar m) ℂ} (hf : f ≠ 0) {r : ℝ} :
    T.towerDeg f < r ↔ ∀ d ∈ f.support, Finsupp.weight T.towerWeight d < r :=
  MvPolynomial.realWeightedDeg_lt_iff T.towerWeight hf

theorem towerDeg_monomial (d : TowerVar m →₀ ℕ) {c : ℂ} (hc : c ≠ 0) :
    T.towerDeg (monomial d c) = Finsupp.weight T.towerWeight d :=
  MvPolynomial.realWeightedDeg_monomial T.towerWeight d hc

theorem towerDeg_C {c : ℂ} (hc : c ≠ 0) : T.towerDeg (C c) = 0 :=
  MvPolynomial.realWeightedDeg_C T.towerWeight hc

@[simp]
theorem towerDeg_one : T.towerDeg 1 = 0 :=
  MvPolynomial.realWeightedDeg_one T.towerWeight

@[simp]
theorem towerDeg_X_t : T.towerDeg (X (.t : TowerVar m)) = 1 := by
  rw [towerDeg_def, MvPolynomial.realWeightedDeg_X, T.towerWeight_t]

@[simp]
theorem towerDeg_X_delta (i : Fin m) :
    T.towerDeg (X (.delta i : TowerVar m)) = T.towerDeg (T.g i) / (T.e i : ℝ) := by
  rw [towerDeg_def, MvPolynomial.realWeightedDeg_X, T.towerWeight_delta, ← towerDeg_def]

theorem towerDeg_add_le {f g : MvPolynomial (TowerVar m) ℂ} (hfg : f + g ≠ 0) :
    T.towerDeg (f + g) ≤ max (T.towerDeg f) (T.towerDeg g) :=
  MvPolynomial.realWeightedDeg_add_le T.towerWeight hfg

theorem towerDeg_sub_le {f g : MvPolynomial (TowerVar m) ℂ} (hfg : f - g ≠ 0) :
    T.towerDeg (f - g) ≤ max (T.towerDeg f) (T.towerDeg g) := by
  rw [sub_eq_add_neg] at hfg ⊢
  simpa using T.towerDeg_add_le hfg

theorem towerDeg_mul {f g : MvPolynomial (TowerVar m) ℂ} (hf : f ≠ 0) (hg : g ≠ 0) :
    T.towerDeg (f * g) = T.towerDeg f + T.towerDeg g :=
  MvPolynomial.realWeightedDeg_mul T.towerWeight hf hg

theorem towerDeg_pow {f : MvPolynomial (TowerVar m) ℂ} (hf : f ≠ 0) (k : ℕ) :
    T.towerDeg (f ^ k) = (k : ℝ) * T.towerDeg f :=
  MvPolynomial.realWeightedDeg_pow T.towerWeight hf k

theorem towerDeg_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (TowerVar m) ℂ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    T.towerDeg (∏ i ∈ s, f i) = ∑ i ∈ s, T.towerDeg (f i) :=
  MvPolynomial.realWeightedDeg_prod T.towerWeight s f hf

@[simp]
theorem towerDeg_X_delta_pow_eq (i : Fin m) :
    T.towerDeg (X (.delta i : TowerVar m) ^ T.e i) = T.towerDeg (T.g i) := by
  have he : (T.e i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (T.e_pos i).ne'
  rw [T.towerDeg_pow (X_ne_zero _) (T.e i), T.towerDeg_X_delta i, mul_div_cancel₀ _ he]

@[simp]
theorem coeff_liftTPoly_single (m : ℕ) (p : Polynomial ℂ) (k : ℕ) :
    (liftTPoly m p).coeff (Finsupp.single (.t : TowerVar m) k) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, liftTPoly_C, liftTPoly_X,
      C_mul_X_pow_eq_monomial, coeff_monomial, Polynomial.coeff_C_mul_X_pow]
    by_cases h : n = k
    · subst h; simp
    · have hne : Finsupp.single (.t : TowerVar m) n ≠ Finsupp.single .t k := fun heq ↦
        h (by simpa using congrArg (fun f : TowerVar m →₀ ℕ ↦ f .t) heq)
      simp [Ne.symm h, hne]

theorem towerDeg_liftTPoly {p : Polynomial ℂ} (hp : p ≠ 0) :
    T.towerDeg (liftTPoly m p) = (p.natDegree : ℝ) := by
  have hsupp : ∀ d ∈ (liftTPoly m p).support,
      ∃ k ∈ p.support, d = Finsupp.single (.t : TowerVar m) k := by
    intro d hd
    have hpi : ∀ i : Fin m, d (.delta i) = 0 := fun i ↦
      Nat.eq_zero_of_le_zero ((degreeOf_le_iff.mp (degreeOf_delta_liftTPoly m i p).le) d hd)
    have hdeq : d = Finsupp.single (.t : TowerVar m) (d .t) := by
      ext v
      cases v with
      | t => simp
      | delta i => simp [hpi i]
    refine ⟨d .t, ?_, hdeq⟩
    rw [Polynomial.mem_support_iff, ← coeff_liftTPoly_single m p (d .t), ← hdeq]
    exact mem_support_iff.1 hd
  have hwt_single (k : ℕ) : Finsupp.weight T.towerWeight (Finsupp.single (.t : TowerVar m) k) =
      (k : ℝ) := by
    rw [Finsupp.weight_single, nsmul_eq_mul, T.towerWeight_t, mul_one]
  refine le_antisymm ((T.towerDeg_le_iff ((liftTPoly_eq_zero_iff m p).not.mpr hp)).2 ?_) ?_
  · intro d hd
    obtain ⟨k, hk, rfl⟩ := hsupp d hd
    rw [hwt_single]
    exact Nat.cast_le.mpr (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.1 hk))
  · have hsupp_top : Finsupp.single (.t : TowerVar m) p.natDegree ∈ (liftTPoly m p).support := by
      rw [mem_support_iff, coeff_liftTPoly_single]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp
    simpa [hwt_single] using T.weight_le_towerDeg hsupp_top

theorem towerDeg_pos_of_liftTPoly {p : Polynomial ℂ} (hp : 0 < p.natDegree) :
    0 < T.towerDeg (liftTPoly m p) := by
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
  rw [T.towerDeg_liftTPoly hp0]
  exact Nat.cast_pos.mpr hp

/-! ### 3. Top homogeneous component API and defining equation cancellation analysis -/

@[simp]
theorem topComp_zero : T.topComp 0 = 0 := by
  rw [topComp_def, MvPolynomial.realWeightInitialForm_zero]

@[simp]
theorem topComp_eq_zero_iff (f : MvPolynomial (TowerVar m) ℂ) : T.topComp f = 0 ↔ f = 0 := by
  rw [topComp_def, MvPolynomial.realWeightInitialForm_eq_zero_iff]

@[simp]
theorem topComp_neg (f : MvPolynomial (TowerVar m) ℂ) : T.topComp (-f) = -T.topComp f := by
  rw [topComp_def, MvPolynomial.realWeightInitialForm_neg, ← topComp_def]

@[simp]
theorem topComp_monomial (d : TowerVar m →₀ ℕ) (c : ℂ) :
    T.topComp (monomial d c) = monomial d c :=
  MvPolynomial.realWeightInitialForm_monomial T.towerWeight d c

@[simp]
theorem topComp_C (c : ℂ) : T.topComp (C c) = C c :=
  MvPolynomial.realWeightInitialForm_C T.towerWeight c

@[simp]
theorem topComp_one : T.topComp 1 = 1 :=
  MvPolynomial.realWeightInitialForm_one T.towerWeight

@[simp]
theorem topComp_X (v : TowerVar m) : T.topComp (X v) = X v :=
  MvPolynomial.realWeightInitialForm_X T.towerWeight v

@[simp]
theorem topComp_topComp (f : MvPolynomial (TowerVar m) ℂ) : T.topComp (T.topComp f) = T.topComp f :=
  MvPolynomial.realWeightInitialForm_realWeightInitialForm T.towerWeight f

@[simp]
theorem towerDeg_topComp (f : MvPolynomial (TowerVar m) ℂ) :
    T.towerDeg (T.topComp f) = T.towerDeg f :=
  MvPolynomial.realWeightedDeg_realWeightInitialForm T.towerWeight f

@[simp]
theorem topComp_mul (f g : MvPolynomial (TowerVar m) ℂ) :
    T.topComp (f * g) = T.topComp f * T.topComp g :=
  MvPolynomial.realWeightInitialForm_mul T.towerWeight f g

theorem topComp_C_mul (c : ℂ) (f : MvPolynomial (TowerVar m) ℂ) :
    T.topComp (C c * f) = C c * T.topComp f :=
  MvPolynomial.realWeightInitialForm_C_mul T.towerWeight c f

@[simp]
theorem topComp_pow (f : MvPolynomial (TowerVar m) ℂ) (k : ℕ) :
    T.topComp (f ^ k) = T.topComp f ^ k :=
  MvPolynomial.realWeightInitialForm_pow T.towerWeight f k

theorem topComp_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (TowerVar m) ℂ) :
    T.topComp (∏ i ∈ s, f i) = ∏ i ∈ s, T.topComp (f i) :=
  MvPolynomial.realWeightInitialForm_prod T.towerWeight s f

theorem coeff_topComp (f : MvPolynomial (TowerVar m) ℂ) (d : TowerVar m →₀ ℕ) :
    (T.topComp f).coeff d =
      if Finsupp.weight T.towerWeight d = T.towerDeg f then f.coeff d else 0 :=
  MvPolynomial.coeff_realWeightInitialForm T.towerWeight f d

theorem support_topComp (f : MvPolynomial (TowerVar m) ℂ) :
    (T.topComp f).support =
      {d ∈ f.support | Finsupp.weight T.towerWeight d = T.towerDeg f} :=
  MvPolynomial.support_realWeightInitialForm T.towerWeight f

theorem support_topComp_subset (f : MvPolynomial (TowerVar m) ℂ) :
    (T.topComp f).support ⊆ f.support :=
  MvPolynomial.support_realWeightInitialForm_subset T.towerWeight f

theorem isWeightedHomogeneous_topComp (f : MvPolynomial (TowerVar m) ℂ) :
    (T.topComp f).IsWeightedHomogeneous T.towerWeight (T.towerDeg f) :=
  MvPolynomial.isWeightedHomogeneous_realWeightInitialForm T.towerWeight f

theorem topComp_add_of_lt {p q : MvPolynomial (TowerVar m) ℂ} (h : T.towerDeg p < T.towerDeg q) :
    T.topComp (p + q) = T.topComp q := by
  have hq : q ≠ 0 := by
    intro h0
    rw [h0, T.towerDeg_zero] at h
    linarith [T.towerDeg_ge_neg_one p]
  exact MvPolynomial.realWeightInitialForm_add_of_lt T.towerWeight hq h

theorem topComp_add_of_gt {p q : MvPolynomial (TowerVar m) ℂ} (h : T.towerDeg q < T.towerDeg p) :
    T.topComp (p + q) = T.topComp p := by
  rw [add_comm]
  exact T.topComp_add_of_lt h

theorem topComp_add_of_eq {p q : MvPolynomial (TowerVar m) ℂ} (h : T.towerDeg p = T.towerDeg q)
    (hne : T.topComp p + T.topComp q ≠ 0) :
    T.topComp (p + q) = T.topComp p + T.topComp q :=
  MvPolynomial.realWeightInitialForm_add_of_eq T.towerWeight h hne

theorem towerDeg_add_of_lt {p q : MvPolynomial (TowerVar m) ℂ} (h : T.towerDeg p < T.towerDeg q) :
    T.towerDeg (p + q) = T.towerDeg q := by
  rw [← T.towerDeg_topComp (p + q), T.topComp_add_of_lt h, T.towerDeg_topComp]

theorem towerDeg_add_of_gt {p q : MvPolynomial (TowerVar m) ℂ} (h : T.towerDeg q < T.towerDeg p) :
    T.towerDeg (p + q) = T.towerDeg p := by
  rw [add_comm]
  exact T.towerDeg_add_of_lt h

theorem towerDeg_add_of_eq {p q : MvPolynomial (TowerVar m) ℂ} (h : T.towerDeg p = T.towerDeg q)
    (hne : T.topComp p + T.topComp q ≠ 0) :
    T.towerDeg (p + q) = T.towerDeg p := by
  rw [← T.towerDeg_topComp (p + q), T.topComp_add_of_eq h hne, T.towerDeg_def]
  exact ((T.isWeightedHomogeneous_topComp p).add
    (h ▸ T.isWeightedHomogeneous_topComp q)).realWeightedDeg_eq hne

@[simp]
theorem topComp_liftTPoly (p : Polynomial ℂ) :
    T.topComp (liftTPoly m p) = C p.leadingCoeff * X (.t : TowerVar m) ^ p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  have hhom : (C p.leadingCoeff * X (.t : TowerVar m) ^ p.natDegree).IsWeightedHomogeneous
      T.towerWeight (p.natDegree : ℝ) := by
    rw [C_mul_X_pow_eq_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by simp [Finsupp.weight_single, T.towerWeight_t])
  have hdiff : ∀ d ∈ (liftTPoly m p - C p.leadingCoeff * X (.t : TowerVar m) ^ p.natDegree).support,
      Finsupp.weight T.towerWeight d < (p.natDegree : ℝ) := by
    intro d hd
    rw [mem_support_iff, coeff_sub, C_mul_X_pow_eq_monomial, coeff_monomial] at hd
    by_cases hdt : d = Finsupp.single (.t : TowerVar m) p.natDegree
    · exfalso
      apply hd
      subst hdt
      rw [coeff_liftTPoly_single, ite_eq_left rfl, Polynomial.leadingCoeff, sub_self]
    · simp only [ite_eq_right (Ne.symm hdt), sub_zero] at hd
      have hds : d ∈ (liftTPoly m p).support := mem_support_iff.mpr hd
      have hlt : Finsupp.weight T.towerWeight d ≤ T.towerDeg (liftTPoly m p) :=
        T.weight_le_towerDeg hds
      rw [T.towerDeg_liftTPoly hp] at hlt
      refine lt_of_le_of_ne hlt ?_
      intro heq
      apply hdt
      have hpi : ∀ i : Fin m, d (.delta i) = 0 := fun i ↦
        Nat.eq_zero_of_le_zero ((degreeOf_le_iff.mp (degreeOf_delta_liftTPoly m i p).le) d hds)
      have hdeq : d = Finsupp.single (.t : TowerVar m) (d .t) := by
        ext v
        cases v with
        | t => simp
        | delta i => simp [hpi i]
      have hwt : Finsupp.weight T.towerWeight d = (d .t : ℝ) := by
        rw [hdeq, Finsupp.weight_single, nsmul_eq_mul, T.towerWeight_t, mul_one,
          Finsupp.single_eq_same]
      have hdt_eq : d .t = p.natDegree := Nat.cast_injective (hwt.symm.trans heq)
      rw [hdeq, hdt_eq]
  have hne : C p.leadingCoeff * X (.t : TowerVar m) ^ p.natDegree ≠
      (0 : MvPolynomial (TowerVar m) ℂ) := by
    rw [C_mul_X_pow_eq_monomial, ne_eq, monomial_eq_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  have heq : T.topComp (liftTPoly m p) =
      T.topComp (C p.leadingCoeff * X (.t : TowerVar m) ^ p.natDegree) := by
    refine MvPolynomial.realWeightInitialForm_eq_of_sub_support_lt T.towerWeight hne ?_
    intro d hd
    have hdeg_mon : MvPolynomial.realWeightedDeg T.towerWeight
        (C p.leadingCoeff * X (.t : TowerVar m) ^ p.natDegree) = (p.natDegree : ℝ) := by
      rw [hhom.realWeightedDeg_eq hne]
    rw [hdeg_mon]
    exact hdiff d hd
  rw [heq]
  exact hhom.realWeightInitialForm

theorem topComp_E_eq (i : Fin m) :
    T.topComp (T.E i) = X (.delta i : TowerVar m) ^ T.e i - T.topComp (T.g i) := by
  have hne : X (.delta i : TowerVar m) ^ T.e i - T.topComp (T.g i) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : MvPolynomial (TowerVar m) ℂ ↦
      f.coeff (Finsupp.single (.delta i) (T.e i))) h0
    have hcoeff_g : (T.topComp (T.g i)).coeff (Finsupp.single (.delta i) (T.e i)) = 0 := by
      rw [notMem_support_iff.1]
      intro hmem
      have hsub := T.support_topComp_subset (T.g i) hmem
      have hdeg0 := Nat.eq_zero_of_le_zero ((degreeOf_le_iff.mp (T.g_vars i i le_rfl).le) _ hsub)
      simp only [Finsupp.single_eq_same] at hdeg0
      exact (T.e_pos i).ne' hdeg0
    simp only [coeff_sub, X_pow_eq_monomial, coeff_monomial, hcoeff_g, sub_zero] at hc
    exact one_ne_zero hc
  have hdeg : T.towerDeg (X (.delta i : TowerVar m) ^ T.e i) = T.towerDeg (-T.g i) := by
    rw [T.towerDeg_X_delta_pow_eq, T.towerDeg_neg]
  have hne' : T.topComp (X (.delta i : TowerVar m) ^ T.e i) + T.topComp (-T.g i) ≠ 0 := by
    rw [topComp_pow, topComp_X, topComp_neg, ← sub_eq_add_neg]
    exact hne
  rw [E_def, sub_eq_add_neg, T.topComp_add_of_eq hdeg hne', topComp_pow, topComp_X, topComp_neg,
    sub_eq_add_neg]

@[simp]
theorem towerDeg_E_eq (i : Fin m) : T.towerDeg (T.E i) = T.towerDeg (T.g i) := by
  have hdeg : T.towerDeg (X (.delta i : TowerVar m) ^ T.e i) = T.towerDeg (-T.g i) := by
    rw [T.towerDeg_X_delta_pow_eq, T.towerDeg_neg]
  have hne : T.topComp (X (.delta i : TowerVar m) ^ T.e i) + T.topComp (-T.g i) ≠ 0 := by
    rw [topComp_pow, topComp_X, topComp_neg, ← sub_eq_add_neg, ← T.topComp_E_eq i]
    exact (T.topComp_eq_zero_iff (T.E i)).not.mpr (T.E_ne_zero i)
  rw [E_def, sub_eq_add_neg, T.towerDeg_add_of_eq hdeg hne, T.towerDeg_X_delta_pow_eq]

/-! ### 4. Variable rescaling (conjugations) preserves degree and commutes with `topComp` -/

/-- Algebra endomorphism scaling each variable `v : TowerVar m` by a scalar `u v : ℂ`. -/
@[expose]
noncomputable def scaleVars (u : TowerVar m → ℂ) :
    MvPolynomial (TowerVar m) ℂ →ₐ[ℂ] MvPolynomial (TowerVar m) ℂ :=
  aeval fun v ↦ C (u v) * X v

theorem scaleVars_def (u : TowerVar m → ℂ) :
    scaleVars u = aeval (fun v ↦ C (u v) * X v) := rfl

theorem scaleVars_C (u : TowerVar m → ℂ) (c : ℂ) : scaleVars u (C c) = C c := by
  simp [scaleVars_def]

@[simp]
theorem scaleVars_X (u : TowerVar m → ℂ) (v : TowerVar m) :
    scaleVars u (X v) = C (u v) * X v := by
  rw [scaleVars_def, aeval_X]

@[simp]
theorem scaleVars_monomial (u : TowerVar m → ℂ) (d : TowerVar m →₀ ℕ) (c : ℂ) :
    scaleVars u (monomial d c) =
      monomial d (c * ∏ v ∈ d.support, u v ^ d v) := by
  rw [monomial_eq, map_mul, scaleVars_C, map_finsuppProd]
  simp only [map_pow, scaleVars_X, mul_pow]
  rw [Finsupp.prod, Finset.prod_mul_distrib]
  simp only [← C_pow]
  rw [← map_prod, ← mul_assoc, ← map_mul, monomial_eq, Finsupp.prod]

theorem coeff_scaleVars (u : TowerVar m → ℂ) (f : MvPolynomial (TowerVar m) ℂ)
    (d : TowerVar m →₀ ℕ) :
    (scaleVars u f).coeff d = f.coeff d * ∏ v ∈ d.support, u v ^ d v := by
  conv_lhs => rw [f.as_sum, map_sum, coeff_sum]
  simp only [scaleVars_monomial, coeff_monomial]
  by_cases hd : d ∈ f.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro e _ hed; simp [hed]
    · intro hnt; exact absurd hd hnt
  · rw [Finset.sum_eq_zero]
    · simp [notMem_support_iff.1 hd]
    · intro e he
      rw [ite_eq_right]
      intro hed
      exact absurd (hed ▸ he) hd

theorem support_scaleVars_of_ne_zero {u : TowerVar m → ℂ} (hu : ∀ v, u v ≠ 0)
    (f : MvPolynomial (TowerVar m) ℂ) : (scaleVars u f).support = f.support := by
  ext d
  simp only [mem_support_iff, coeff_scaleVars, mul_ne_zero_iff]
  have hprod : (∏ v ∈ d.support, u v ^ d v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (hu v)
  simp [hprod]

@[simp]
theorem towerDeg_scaleVars {u : TowerVar m → ℂ} (hu : ∀ v, u v ≠ 0)
    (f : MvPolynomial (TowerVar m) ℂ) : T.towerDeg (scaleVars u f) = T.towerDeg f := by
  by_cases hf : f = 0
  · simp [hf]
  have hsf : scaleVars u f ≠ 0 := by
    rw [← support_nonempty, support_scaleVars_of_ne_zero hu, support_nonempty]
    exact hf
  refine le_antisymm ((T.towerDeg_le_iff hsf).2 fun d hd ↦ ?_)
    ((T.towerDeg_le_iff hf).2 fun d hd ↦ ?_)
  · rw [support_scaleVars_of_ne_zero hu] at hd
    exact T.weight_le_towerDeg hd
  · rw [← support_scaleVars_of_ne_zero hu] at hd
    exact T.weight_le_towerDeg hd

@[simp]
theorem topComp_scaleVars {u : TowerVar m → ℂ} (hu : ∀ v, u v ≠ 0)
    (f : MvPolynomial (TowerVar m) ℂ) : T.topComp (scaleVars u f) = scaleVars u (T.topComp f) := by
  ext d
  rw [coeff_topComp, coeff_scaleVars, coeff_scaleVars, coeff_topComp, T.towerDeg_scaleVars hu]
  split_ifs <;> simp

end RadicalTower

end

end Papers.arxiv_2303_00368
