module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Felix Weiß, "An Exact
   Penalty Approach for General $ \ell_0 $-Sparse Optimization Problems", arXiv:2312.15706,
   https://arxiv.org/abs/2312.15706. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15706.Defs

/-!
# Exact Reformulation Equivalence for $\ell_0$-Sparse Optimization

Formalization of Section 3, the complementarity-reformulation
local/global minimum equivalence from Section 4 (`\label{SPOcp}`, L1389--1400), and the
positive-negative variable-splitting local-minimum example from Section 7.3 (L2995--3005) of
Christian Kanzow and Felix Weiß, *An Exact Penalty Approach for General $\ell_0$-Sparse
Optimization Problems* (`arXiv:2312.15706`, `main_penalty.tex`).

## Main declarations

- **Reformulation objective & Lemma 3.2**: `spoRefObj`, `spoRefObj_def`,
  `spoRefObj_apply`, `penaltyFun_canonicalY`, `mul_l0Norm_le_penaltyFun_sub_totalMinVal`,
  `mul_l0Norm_eq_penaltyFun_sub_totalMinVal_iff`,
  `mul_l0Norm_eq_penaltyFun_sub_totalMinVal_iff_eq_canonicalY`,
  `apply_eq_of_isLocalMinOn_spoRef`, `snd_eq_canonicalY_of_isLocalMinOn_spoRef`,
  `snd_eq_canonicalY_of_isMinOn_spoRef`.
- **Theorems 3.3 & 3.4**:
  `isLocalMinOn_spoRef_of_isLocalMinOn_spo`, `isLocalMinOn_spo_of_isLocalMinOn_spoRef`,
  `isLocalMinOn_spo_iff_isLocalMinOn_spoRef`, `isMinOn_spo_of_isMinOn_spoRef`,
  `isMinOn_spo_iff_isMinOn_spoRef`.
- **Complementarity reformulation `(SPOcp)` (Sec. 4, L1389--1400)**:
  `snd_eq_canonicalY_of_isLocalMinOn_spoCp`, `snd_eq_canonicalY_of_isMinOn_spoCp`,
  `isLocalMinOn_spo_of_isLocalMinOn_spoCp`, `isLocalMinOn_spo_iff_isLocalMinOn_spoCp`,
  `isMinOn_spo_of_isMinOn_spoCp`, `isMinOn_spo_iff_isMinOn_spoCp`, plus `SparseProgram` bridges
  for `spRefNLP`, `spCpNLP`, and `spCpScalarNLP`.
- **Witnesses & Section 7.3 split example**: `exists_nontrivial_reformulation_witness`,
  `isLocalMin_sq_add_l0Norm_iff`, `isMinOn_sq_add_l0Norm_iff`,
  `isMinOn_split_sq_add_l0Norm_iff`, `isLocalMinOn_split_sq_add_l0Norm_of_nonneg`,
  `isLocalMinOn_split_sq_add_l0Norm_iff`, `not_mem_nonneg_split_of_neg`.

## Source correspondence

- Sec. 3, Sec. 4 (`\label{SPOcp}`,
  L1389--1400), and Sec. 7.3 (L2995--3005).

## Formalization Notes

- Sec. 7.3 (L3004): for $\min_{x^+, x^- \ge 0} (x^+ - x^-)^2 + \|(x^+, x^-)\|_0$, feasibility
  $x^+, x^- \ge 0$ restricts the diagonal local minima $\lambda (1, 1)$ to $\lambda \ge 0$
  (`isLocalMinOn_split_sq_add_l0Norm_iff`, `not_mem_nonneg_split_of_neg`).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators

namespace Papers.arxiv_2312_15706

/-! ### 1. Reformulation Objective -/

section Objective
variable {n : ℕ}

/-- Objective function $f(x) + p^\rho(y)$ of the smooth reformulations `(SPOref)` and `(SPOcp)`. -/
def spoRefObj (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : Fin n → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ := f z.1 + penaltyFun p z.2
lemma spoRefObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : Fin n → ℝ → ℝ) :
    spoRefObj f p = fun z ↦ f z.1 + penaltyFun p z.2 := rfl
@[simp, grind =] lemma spoRefObj_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : Fin n → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    spoRefObj f p z = f z.1 + penaltyFun p z.2 := rfl
end Objective

/-! ### 2. Lemma 3.2: Properties of the Separable Penalty -/

section Lemma32
variable {n : ℕ}

/-- Evaluation of `penaltyFun p` at `canonicalY s x`: $p^\rho(y^*(x)) = \rho \|x\|_0 + M^\rho$. -/
theorem penaltyFun_canonicalY {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hp : IsSparsePenaltyFamily ρ p s) (x : EuclideanSpace ℝ (Fin n)) :
    penaltyFun p (canonicalY s x) = ρ * (EuclideanSpace.l0Norm x : ℝ) + totalMinVal p s := by
  classical
  rw [mul_l0Norm_eq_sum_ite, penaltyFun_apply, totalMinVal_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i = 0
  · simp [mem_zeroIndices_iff, hi]
  · simp only [mem_zeroIndices_iff, hi, ↓reduceIte, canonicalY_apply_of_ne_zero s hi]
    linarith [(hp i).zero_sub_min_eq]

/-- Lemma 3.2(a): for every feasible point `(x, y)` of `(SPOref)`,
$\rho \|x\|_0 \le p^\rho(y) - M^\rho$. -/
theorem mul_l0Norm_le_penaltyFun_sub_totalMinVal
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hp : IsSparsePenaltyFamily ρ p s) (hz : z ∈ spoRefFeasible X) :
    ρ * (EuclideanSpace.l0Norm z.1 : ℝ) ≤ penaltyFun p z.2 - totalMinVal p s := by
  classical
  rw [mul_l0Norm_eq_sum_ite, penaltyFun_apply, totalMinVal_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : z.1 i = 0
  · simp only [mem_zeroIndices_iff, hi, ↓reduceIte, sub_nonneg]; exact (hp i).le_apply (z.2 i)
  · have hyi : z.2 i = 0 := (mul_eq_zero.mp (hz.2 i)).resolve_left hi
    simp only [mem_zeroIndices_iff, hi, ↓reduceIte, hyi]; exact (hp i).zero_sub_min_eq.symm.le

/-- Lemma 3.2(b): for a feasible point `(x, y)` of `(SPOref)`,
$\rho \|x\|_0 = p^\rho(y) - M^\rho$ holds if and only if $y_i = s_i^\rho$ for all $i \in I_0(x)$. -/
theorem mul_l0Norm_eq_penaltyFun_sub_totalMinVal_iff
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hp : IsSparsePenaltyFamily ρ p s) (hz : z ∈ spoRefFeasible X) :
    ρ * (EuclideanSpace.l0Norm z.1 : ℝ) = penaltyFun p z.2 - totalMinVal p s ↔
      ∀ i ∈ zeroIndices z.1, z.2 i = s i := by
  classical
  rw [mul_l0Norm_eq_sum_ite, penaltyFun_apply, totalMinVal_def, ← Finset.sum_sub_distrib]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (if i ∈ zeroIndices z.1 then (0 : ℝ) else ρ) ≤ p i (z.2 i) - p i (s i) := fun i _ ↦ by
    by_cases hi : z.1 i = 0
    · simp only [mem_zeroIndices_iff, hi, ↓reduceIte, sub_nonneg]; exact (hp i).le_apply (z.2 i)
    · have hyi : z.2 i = 0 := (mul_eq_zero.mp (hz.2 i)).resolve_left hi
      simp only [mem_zeroIndices_iff, hi, ↓reduceIte, hyi]; exact (hp i).zero_sub_min_eq.symm.le
  rw [Finset.sum_eq_sum_iff_of_le hle]
  refine ⟨fun heq i hi ↦ ?_, fun hall i _ ↦ ?_⟩
  · have hi' := heq i (Finset.mem_univ i); simp only [hi, ↓reduceIte] at hi'
    exact ((hp i).eq_min_iff (z.2 i)).mp (by linarith)
  · by_cases hi : z.1 i = 0
    · simp [mem_zeroIndices_iff, hi, hall i hi]
    · have hyi : z.2 i = 0 := (mul_eq_zero.mp (hz.2 i)).resolve_left hi
      simp only [mem_zeroIndices_iff, hi, ↓reduceIte, hyi]; exact (hp i).zero_sub_min_eq.symm

/-- For a feasible point `z` of `(SPOref)`, equality $\rho \|x\|_0 = p^\rho(y) - M^\rho$ holds
if and only if $y = y^*(x)$ (Eq. `\label{Eq:y-star}`). -/
theorem mul_l0Norm_eq_penaltyFun_sub_totalMinVal_iff_eq_canonicalY
    {X : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hp : IsSparsePenaltyFamily ρ p s) (hz : z ∈ spoRefFeasible X) :
    ρ * (EuclideanSpace.l0Norm z.1 : ℝ) = penaltyFun p z.2 - totalMinVal p s ↔
      z.2 = canonicalY s z.1 := by
  rw [mul_l0Norm_eq_penaltyFun_sub_totalMinVal_iff hp hz]
  refine ⟨fun hall ↦ ?_, fun hy i hi ↦ by rw [hy, canonicalY_apply_of_eq_zero s hi]⟩
  ext i; by_cases hi : z.1 i = 0
  · rw [canonicalY_apply_of_eq_zero s hi]; exact hall i hi
  · rw [canonicalY_apply_of_ne_zero s hi]; exact (mul_eq_zero.mp (hz.2 i)).resolve_left hi

private lemma apply_eq_of_isLocalMinOn_coordStep
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    {zStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hp : IsSparsePenaltyFamily ρ p s) (hmin : IsLocalMinOn (spoRefObj f p) S zStar)
    (hmem : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (zStar.1, zStar.2 + (t * (s i - zStar.2 i)) • EuclideanSpace.single i (1 : ℝ)) ∈ S) :
    zStar.2 i = s i := by
  by_contra hne
  let γ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun t ↦ (zStar.1, zStar.2 + (t * (s i - zStar.2 i)) • EuclideanSpace.single i (1 : ℝ))
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = zStar := by simp [γ]
  have hmin' : ∀ᶠ z in 𝓝 zStar, z ∈ S → spoRefObj f p zStar ≤ spoRefObj f p z := by
    simpa [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] using hmin
  rcases Metric.eventually_nhds_iff.mp ((hγ0 ▸ hγ_cont.tendsto 0).eventually hmin') with
    ⟨δ, hδ, hball⟩
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht0 : 0 < t := lt_min (half_pos hδ) (by norm_num)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have htdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith [min_le_left (δ / 2) (1 / 2)]
  have hle : spoRefObj f p zStar ≤ spoRefObj f p (γ t) := hball htdist (hmem t ⟨ht0, ht1⟩)
  have hdiff : penaltyFun p (γ t).2 - penaltyFun p zStar.2 =
      p i ((1 - t) * zStar.2 i + t * s i) - p i (zStar.2 i) := by
    rw [penaltyFun_apply, penaltyFun_apply, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · have hsingle : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp
      rw [show (γ t).2 i = (1 - t) * zStar.2 i + t * s i by
        simp only [γ, PiLp.add_apply, PiLp.smul_apply, hsingle, smul_eq_mul, mul_one]; ring]
    · intro j _ hji; simp [γ, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hconv : p i ((1 - t) * zStar.2 i + t * s i) ≤ (1 - t) * p i (zStar.2 i) + t * p i (s i) := by
    simpa [smul_eq_mul] using (hp i).convexOn.2 (Set.mem_univ (zStar.2 i)) (Set.mem_univ (s i))
      (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
  simp only [spoRefObj_apply, γ] at hle; nlinarith [(hp i).lt_of_ne hne]

/-- Lemma 3.2(c): at any local minimum `(x*, y*)` of `(SPOref)`,
$y_i^* = s_i^\rho$ for every $i \in I_0(x^*)$. -/
theorem apply_eq_of_isLocalMinOn_spoRef
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    {zStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hp : IsSparsePenaltyFamily ρ p s) (hz : zStar ∈ spoRefFeasible X)
    (hmin : IsLocalMinOn (spoRefObj f p) (spoRefFeasible X) zStar) :
    ∀ i ∈ zeroIndices zStar.1, zStar.2 i = s i := fun i hi ↦ by
  refine apply_eq_of_isLocalMinOn_coordStep hp hmin fun t _ ↦ ⟨hz.1, fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; rw [mem_zeroIndices_iff.mp hi, zero_mul]
  · simp [hji, hz.2 j]

/-- Corollary of Lemma 3.2(c) (Eq. `\label{Eq:y-star}`): at any local minimum `zStar` of `(SPOref)`,
the auxiliary component is uniquely determined as `zStar.2 = canonicalY s zStar.1`. -/
theorem snd_eq_canonicalY_of_isLocalMinOn_spoRef
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    {zStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hp : IsSparsePenaltyFamily ρ p s) (hz : zStar ∈ spoRefFeasible X)
    (hmin : IsLocalMinOn (spoRefObj f p) (spoRefFeasible X) zStar) :
    zStar.2 = canonicalY s zStar.1 := by
  have hall := apply_eq_of_isLocalMinOn_spoRef hp hz hmin
  ext i; by_cases hi : zStar.1 i = 0
  · rw [canonicalY_apply_of_eq_zero s hi]; exact hall i hi
  · rw [canonicalY_apply_of_ne_zero s hi]; exact (mul_eq_zero.mp (hz.2 i)).resolve_left hi

/-- Global-minimum version of Eq. `\label{Eq:y-star}` for `(SPOref)`: at any global minimum
`zStar` of `(SPOref)`, `zStar.2 = canonicalY s zStar.1`. -/
theorem snd_eq_canonicalY_of_isMinOn_spoRef
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    {zStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hp : IsSparsePenaltyFamily ρ p s) (hz : zStar ∈ spoRefFeasible X)
    (hmin : IsMinOn (spoRefObj f p) (spoRefFeasible X) zStar) :
    zStar.2 = canonicalY s zStar.1 := by
  have hle : spoRefObj f p zStar ≤ spoRefObj f p (zStar.1, canonicalY s zStar.1) :=
    hmin ⟨hz.1, mul_canonicalY_eq_zero s zStar.1⟩
  have hlb := mul_l0Norm_le_penaltyFun_sub_totalMinVal hp hz
  have hval := penaltyFun_canonicalY hp zStar.1
  simp only [spoRefObj_apply] at hle
  exact (mul_l0Norm_eq_penaltyFun_sub_totalMinVal_iff_eq_canonicalY hp hz).mp (by linarith)
end Lemma32

/-! ### 3. Theorem 3.3: Equivalence of Local Minima -/

section Theorem33
variable {n : ℕ}

/-- Forward direction of Theorem 3.3: if `xStar ∈ X` is a local
minimum of `(SPO)`, then `(xStar, canonicalY s xStar)` is feasible and a local minimum of
`(SPOref)`. No continuity assumption on `f` is needed. -/
theorem isLocalMinOn_spoRef_of_isLocalMinOn_spo
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ X) (hp : IsSparsePenaltyFamily ρ p s)
    (hmin : IsLocalMinOn (spoObj f ρ) X xStar) :
    (xStar, canonicalY s xStar) ∈ spoRefFeasible X ∧
      IsLocalMinOn (spoRefObj f p) (spoRefFeasible X) (xStar, canonicalY s xStar) := by
  refine ⟨⟨hx, mul_canonicalY_eq_zero s xStar⟩, ?_⟩
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  filter_upwards [(continuous_fst.continuousAt :
    Tendsto Prod.fst (𝓝 (xStar, canonicalY s xStar)) (𝓝 xStar)).eventually hmin] with z hz_spo hzf
  have hspo : spoObj f ρ xStar ≤ spoObj f ρ z.1 := hz_spo hzf.1
  have hlb := mul_l0Norm_le_penaltyFun_sub_totalMinVal hp hzf
  have hcan := penaltyFun_canonicalY hp xStar
  simp only [spoObj_apply, spoRefObj_apply] at hspo ⊢; linarith

private lemma zeroIndices_eq_of_subset_of_l0Norm_eq {x y : EuclideanSpace ℝ (Fin n)}
    (hsub : zeroIndices x ⊆ zeroIndices y)
    (hcard : EuclideanSpace.l0Norm x = EuclideanSpace.l0Norm y) :
    zeroIndices x = zeroIndices y := by
  classical
  have hfin_sub : Finset.univ.filter (fun i : Fin n ↦ y i ≠ 0) ⊆
      Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0) := fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, fun hxi ↦ hi.2 (hsub hxi)⟩
  have hfin_eq := Finset.eq_of_subset_of_card_le hfin_sub
    (by simpa only [EuclideanSpace.l0Norm_def] using hcard.le)
  ext i
  have hiff : y i ≠ 0 ↔ x i ≠ 0 := by simpa [Finset.mem_filter] using Finset.ext_iff.mp hfin_eq i
  simpa [mem_zeroIndices_iff] using not_iff_not.mp hiff.symm

private lemma isLocalMinOn_spo_of_isLocalMinOn_set
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hp : IsSparsePenaltyFamily ρ p s) (hf : ContinuousAt f xStar)
    (hmin : IsLocalMinOn (spoRefObj f p) S (xStar, canonicalY s xStar))
    (hlift : ∀ x ∈ X, zeroIndices x = zeroIndices xStar → (x, canonicalY s xStar) ∈ S) :
    IsLocalMinOn (spoObj f ρ) X xStar := by
  by_cases hn : IsEmpty (Fin n)
  · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun x _ ↦ by rw [show x = xStar by ext i; exact isEmptyElim i]
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hn
    have hρ : 0 < ρ := (hp i₀).rho_pos
    have hf_ev : ∀ᶠ x in 𝓝 xStar, f xStar - ρ < f x := hf.eventually (Ioi_mem_nhds (by linarith))
    have hmin' : ∀ᶠ z in 𝓝 (xStar, canonicalY s xStar),
        z ∈ S → spoRefObj f p (xStar, canonicalY s xStar) ≤ spoRefObj f p z := by
      simpa [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] using hmin
    have hpair_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, canonicalY s xStar)) := by
      fun_prop
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [eventually_zeroIndices_subset xStar, eventually_l0Norm_ge xStar,
      hf_ev, hpair_cont.continuousAt.eventually hmin'] with x hsub hge hflb hloc hxX
    rcases eq_or_lt_of_le hge with heq | hlt
    · have hobj := hloc (hlift x hxX (zeroIndices_eq_of_subset_of_l0Norm_eq hsub heq.symm))
      simp only [spoRefObj_apply, spoObj_apply] at hobj ⊢; rw [← heq]; linarith
    · have hstep : (EuclideanSpace.l0Norm xStar : ℝ) + 1 ≤ (EuclideanSpace.l0Norm x : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      simp only [spoObj_apply]; nlinarith

/-- Backward direction of Theorem 3.3: if `zStar` is a local
minimum of `(SPOref)` and `f` is continuous at `zStar.1`, then `zStar.2 = canonicalY s zStar.1`
and `zStar.1` is a local minimum of `(SPO)`. -/
theorem isLocalMinOn_spo_of_isLocalMinOn_spoRef
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    {zStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hp : IsSparsePenaltyFamily ρ p s) (hz : zStar ∈ spoRefFeasible X)
    (hmin : IsLocalMinOn (spoRefObj f p) (spoRefFeasible X) zStar) (hf : ContinuousAt f zStar.1) :
    zStar.2 = canonicalY s zStar.1 ∧ IsLocalMinOn (spoObj f ρ) X zStar.1 := by
  have hy : zStar.2 = canonicalY s zStar.1 := snd_eq_canonicalY_of_isLocalMinOn_spoRef hp hz hmin
  have hmin' : IsLocalMinOn (spoRefObj f p) (spoRefFeasible X) (zStar.1, canonicalY s zStar.1) := by
    rwa [← hy]
  refine ⟨hy, isLocalMinOn_spo_of_isLocalMinOn_set hp hf hmin' fun x hxX hzero ↦ ⟨hxX, fun i ↦ ?_⟩⟩
  by_cases hi : x i = 0
  · rw [hi, zero_mul]
  · rw [canonicalY_apply_of_ne_zero s (fun h0 ↦ hi (mem_zeroIndices_iff.mp (hzero.symm ▸ h0))),
      mul_zero]

/-- Theorem 3.3: full equivalence of local minima between
`(SPO)` and `(SPOref)` when `f` is continuous at `xStar`. -/
theorem isLocalMinOn_spo_iff_isLocalMinOn_spoRef
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ X) (hp : IsSparsePenaltyFamily ρ p s) (hf : ContinuousAt f xStar) :
    IsLocalMinOn (spoObj f ρ) X xStar ↔
      IsLocalMinOn (spoRefObj f p) (spoRefFeasible X) (xStar, canonicalY s xStar) :=
  ⟨fun h ↦ (isLocalMinOn_spoRef_of_isLocalMinOn_spo hx hp h).2,
   fun h ↦ (isLocalMinOn_spo_of_isLocalMinOn_spoRef hp
     ⟨hx, mul_canonicalY_eq_zero s xStar⟩ h hf).2⟩
end Theorem33

/-! ### 4. Theorem 3.4: Equivalence of Global Minima -/

section Theorem34
variable {n : ℕ}

/-- Backward direction of Theorem 3.4: any global minimum
`zStar` of `(SPOref)` satisfies `zStar.2 = canonicalY s zStar.1` and has `zStar.1` as a global
minimum of `(SPO)`. No continuity assumption on `f` is required. -/
theorem isMinOn_spo_of_isMinOn_spoRef
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    {zStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hp : IsSparsePenaltyFamily ρ p s) (hz : zStar ∈ spoRefFeasible X)
    (hmin : IsMinOn (spoRefObj f p) (spoRefFeasible X) zStar) :
    zStar.2 = canonicalY s zStar.1 ∧ IsMinOn (spoObj f ρ) X zStar.1 := by
  have hy : zStar.2 = canonicalY s zStar.1 := snd_eq_canonicalY_of_isMinOn_spoRef hp hz hmin
  refine ⟨hy, fun x hxX ↦ ?_⟩
  have hle : spoRefObj f p zStar ≤ spoRefObj f p (x, canonicalY s x) :=
    hmin ⟨hxX, mul_canonicalY_eq_zero s x⟩
  have hcanStar := penaltyFun_canonicalY hp zStar.1
  have hcanX := penaltyFun_canonicalY hp x
  change spoObj f ρ zStar.1 ≤ spoObj f ρ x
  simp only [spoRefObj_apply, spoObj_apply, hy] at hle ⊢; linarith

/-- Theorem 3.4: full equivalence of global minima between
`(SPO)` and `(SPOref)`. No continuity assumption on `f` or closedness of `X` is required. -/
theorem isMinOn_spo_iff_isMinOn_spoRef
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ X) (hp : IsSparsePenaltyFamily ρ p s) :
    IsMinOn (spoObj f ρ) X xStar ↔
      IsMinOn (spoRefObj f p) (spoRefFeasible X) (xStar, canonicalY s xStar) := by
  refine ⟨fun hmin z hz_feas ↦ ?_, fun hmin ↦
    (isMinOn_spo_of_isMinOn_spoRef hp ⟨hx, mul_canonicalY_eq_zero s xStar⟩ hmin).2⟩
  have hspo : spoObj f ρ xStar ≤ spoObj f ρ z.1 := hmin hz_feas.1
  have hlb := mul_l0Norm_le_penaltyFun_sub_totalMinVal hp hz_feas
  have hcan := penaltyFun_canonicalY hp xStar
  change spoRefObj f p (xStar, canonicalY s xStar) ≤ spoRefObj f p z
  simp only [spoObj_apply, spoRefObj_apply] at hspo ⊢; linarith
end Theorem34

/-! ### 5. Complementarity Reformulation `(SPOcp)` Equivalence (Section 4, L1389--1400) -/

section ComplementarityReformulation
variable {n : ℕ}

/-- At any local minimum `zStar` of `(SPOcp)`, the auxiliary variable is uniquely determined by
Eq. `\label{Eq:y-star}`: `zStar.2 = canonicalY s zStar.1`. -/
theorem snd_eq_canonicalY_of_isLocalMinOn_spoCp
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    {zStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hp : IsSparsePenaltyFamily ρ p s) (hz : zStar ∈ spoCpFeasible X)
    (hmin : IsLocalMinOn (spoRefObj f p) (spoCpFeasible X) zStar) :
    zStar.2 = canonicalY s zStar.1 := by
  ext i; by_cases hi : zStar.1 i = 0
  · rw [canonicalY_apply_of_eq_zero s hi]
    refine apply_eq_of_isLocalMinOn_coordStep hp hmin fun t ht ↦
      ⟨hz.1, hz.2.1, fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hji : j = i
      · subst hji
        have hsingle : (EuclideanSpace.single j (1 : ℝ)) j = 1 := by simp
        simp only [PiLp.add_apply, PiLp.smul_apply, hsingle, smul_eq_mul, mul_one]
        rw [show zStar.2 j + t * (s j - zStar.2 j) = (1 - t) * zStar.2 j + t * s j by ring]
        nlinarith [hz.2.2.1 j, (hp j).s_pos, ht.1, ht.2]
      · simp [hji, hz.2.2.1 j]
    · by_cases hji : j = i
      · subst hji; rw [hi, zero_mul]
      · simp [hji, hz.2.2.2 j]
  · rw [canonicalY_apply_of_ne_zero s hi]; exact (mul_eq_zero.mp (hz.2.2.2 i)).resolve_left hi

/-- Global-minimum version of Eq. `\label{Eq:y-star}` for `(SPOcp)`: at any global minimum
`zStar` of `(SPOcp)`, `zStar.2 = canonicalY s zStar.1`. -/
theorem snd_eq_canonicalY_of_isMinOn_spoCp
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    {zStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hp : IsSparsePenaltyFamily ρ p s) (hz : zStar ∈ spoCpFeasible X)
    (hmin : IsMinOn (spoRefObj f p) (spoCpFeasible X) zStar) :
    zStar.2 = canonicalY s zStar.1 := by
  have hle : spoRefObj f p zStar ≤ spoRefObj f p (zStar.1, canonicalY s zStar.1) :=
    hmin ⟨hz.1, hz.2.1, canonicalY_nonneg (fun i ↦ (hp i).s_pos.le) zStar.1,
      mul_canonicalY_eq_zero s zStar.1⟩
  have hlb := mul_l0Norm_le_penaltyFun_sub_totalMinVal hp (spoCpFeasible_subset_spoRefFeasible X hz)
  have hval := penaltyFun_canonicalY hp zStar.1
  simp only [spoRefObj_apply] at hle
  exact (mul_l0Norm_eq_penaltyFun_sub_totalMinVal_iff_eq_canonicalY hp
    (spoCpFeasible_subset_spoRefFeasible X hz)).mp (by linarith)

/-- Backward direction for local minima of `(SPOcp)` (Sec. 4, L1389--1400): when $X \subseteq
\mathbb{R}^n_{\ge 0}$ and `f` is continuous at `zStar.1`, any local minimum `zStar` of `(SPOcp)`
satisfies `zStar.2 = canonicalY s zStar.1` and gives a local minimum `zStar.1` of `(SPO)`. -/
theorem isLocalMinOn_spo_of_isLocalMinOn_spoCp
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    {zStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hX_nonneg : ∀ x ∈ X, ∀ i, 0 ≤ x i) (hp : IsSparsePenaltyFamily ρ p s)
    (hz : zStar ∈ spoCpFeasible X)
    (hmin : IsLocalMinOn (spoRefObj f p) (spoCpFeasible X) zStar) (hf : ContinuousAt f zStar.1) :
    zStar.2 = canonicalY s zStar.1 ∧ IsLocalMinOn (spoObj f ρ) X zStar.1 := by
  have hy : zStar.2 = canonicalY s zStar.1 := snd_eq_canonicalY_of_isLocalMinOn_spoCp hp hz hmin
  have hmin' : IsLocalMinOn (spoRefObj f p) (spoCpFeasible X) (zStar.1, canonicalY s zStar.1) := by
    rwa [← hy]
  refine ⟨hy, isLocalMinOn_spo_of_isLocalMinOn_set hp hf hmin' fun x hxX hzero ↦
    ⟨hxX, hX_nonneg x hxX, canonicalY_nonneg (fun i ↦ (hp i).s_pos.le) zStar.1, fun i ↦ ?_⟩⟩
  by_cases hi : x i = 0
  · rw [hi, zero_mul]
  · rw [canonicalY_apply_of_ne_zero s (fun h0 ↦ hi (mem_zeroIndices_iff.mp (hzero.symm ▸ h0))),
      mul_zero]

/-- Equivalence of local minima between `(SPO)` and `(SPOcp)` (Sec. 4, L1389--1400) when
$X \subseteq \mathbb{R}^n_{\ge 0}$ and `f` is continuous at `xStar`. -/
theorem isLocalMinOn_spo_iff_isLocalMinOn_spoCp
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ X) (hX_nonneg : ∀ x ∈ X, ∀ i, 0 ≤ x i)
    (hp : IsSparsePenaltyFamily ρ p s) (hf : ContinuousAt f xStar) :
    IsLocalMinOn (spoObj f ρ) X xStar ↔
      IsLocalMinOn (spoRefObj f p) (spoCpFeasible X) (xStar, canonicalY s xStar) :=
  ⟨fun hmin ↦ (isLocalMinOn_spoRef_of_isLocalMinOn_spo hx hp hmin).2.mono
     (spoCpFeasible_subset_spoRefFeasible X),
   fun hmin ↦ (isLocalMinOn_spo_of_isLocalMinOn_spoCp hX_nonneg hp
     ⟨hx, hX_nonneg xStar hx, canonicalY_nonneg (fun i ↦ (hp i).s_pos.le) xStar,
       mul_canonicalY_eq_zero s xStar⟩ hmin hf).2⟩

/-- Backward direction for global minima of `(SPOcp)` (Sec. 4, L1389--1400). -/
theorem isMinOn_spo_of_isMinOn_spoCp
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    {zStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hX_nonneg : ∀ x ∈ X, ∀ i, 0 ≤ x i) (hp : IsSparsePenaltyFamily ρ p s)
    (hz : zStar ∈ spoCpFeasible X) (hmin : IsMinOn (spoRefObj f p) (spoCpFeasible X) zStar) :
    zStar.2 = canonicalY s zStar.1 ∧ IsMinOn (spoObj f ρ) X zStar.1 := by
  have hy : zStar.2 = canonicalY s zStar.1 := snd_eq_canonicalY_of_isMinOn_spoCp hp hz hmin
  refine ⟨hy, fun x hxX ↦ ?_⟩
  have hle : spoRefObj f p zStar ≤ spoRefObj f p (x, canonicalY s x) :=
    hmin ⟨hxX, hX_nonneg x hxX, canonicalY_nonneg (fun i ↦ (hp i).s_pos.le) x,
      mul_canonicalY_eq_zero s x⟩
  have hcanStar := penaltyFun_canonicalY hp zStar.1
  have hcanX := penaltyFun_canonicalY hp x
  change spoObj f ρ zStar.1 ≤ spoObj f ρ x
  simp only [spoRefObj_apply, spoObj_apply, hy] at hle ⊢; linarith

/-- Equivalence of global minima between `(SPO)` and `(SPOcp)` (Sec. 4, L1389--1400) when
$X \subseteq \mathbb{R}^n_{\ge 0}$. -/
theorem isMinOn_spo_iff_isMinOn_spoCp
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ : ℝ} {p : Fin n → ℝ → ℝ} {s : Fin n → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ X) (hX_nonneg : ∀ x ∈ X, ∀ i, 0 ≤ x i) (hp : IsSparsePenaltyFamily ρ p s) :
    IsMinOn (spoObj f ρ) X xStar ↔
      IsMinOn (spoRefObj f p) (spoCpFeasible X) (xStar, canonicalY s xStar) :=
  ⟨fun hmin ↦ ((isMinOn_spo_iff_isMinOn_spoRef hx hp).mp hmin).of_subset
     (spoCpFeasible_subset_spoRefFeasible X),
   fun hmin ↦ (isMinOn_spo_of_isMinOn_spoCp hX_nonneg hp
     ⟨hx, hX_nonneg xStar hx, canonicalY_nonneg (fun i ↦ (hp i).s_pos.le) xStar,
       mul_canonicalY_eq_zero s xStar⟩ hmin).2⟩
end ComplementarityReformulation

/-! ### 6. Convenience Specializations for `SparseProgram` -/

namespace SparseProgram
variable {n m p : ℕ}

/-- Local-minimum equivalence between `(SPO)` and `P.spRefNLP pen`. -/
theorem isLocalMinOn_spo_iff_isLocalMinOn_spRefNLP (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsFeasible xStar) (hpen : IsSparsePenaltyFamily ρ pen s)
    (hf : ContinuousAt P.obj xStar) :
    IsLocalMinOn (spoObj P.obj ρ) P.feasibleSet xStar ↔
      IsLocalMinOn (P.spRefNLP pen).obj (P.spRefNLP pen).feasibleSet (xStar, canonicalY s xStar) :=
  P.feasibleSet_spRefNLP pen ▸ isLocalMinOn_spo_iff_isLocalMinOn_spoRef hx hpen hf

/-- Global-minimum equivalence between `(SPO)` and `P.spRefNLP pen`. -/
theorem isMinOn_spo_iff_isMinOn_spRefNLP (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsFeasible xStar) (hpen : IsSparsePenaltyFamily ρ pen s) :
    IsMinOn (spoObj P.obj ρ) P.feasibleSet xStar ↔
      IsMinOn (P.spRefNLP pen).obj (P.spRefNLP pen).feasibleSet (xStar, canonicalY s xStar) :=
  P.feasibleSet_spRefNLP pen ▸ isMinOn_spo_iff_isMinOn_spoRef hx hpen

/-- Local-minimum equivalence between `(SPO)` and `P.spCpNLP pen`. -/
theorem isLocalMinOn_spo_iff_isLocalMinOn_spCpNLP (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsFeasible xStar) (hpen : IsSparsePenaltyFamily ρ pen s)
    (hf : ContinuousAt P.obj xStar) :
    IsLocalMinOn (spoObj P.obj ρ) P.feasibleSet xStar ↔
      IsLocalMinOn (P.spCpNLP pen).obj (P.spCpNLP pen).feasibleSet (xStar, canonicalY s xStar) :=
  P.feasibleSet_spCpNLP pen ▸
    isLocalMinOn_spo_iff_isLocalMinOn_spoCp hx (fun _ h ↦ h.coord_nonneg) hpen hf

/-- Global-minimum equivalence between `(SPO)` and `P.spCpNLP pen`. -/
theorem isMinOn_spo_iff_isMinOn_spCpNLP (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsFeasible xStar) (hpen : IsSparsePenaltyFamily ρ pen s) :
    IsMinOn (spoObj P.obj ρ) P.feasibleSet xStar ↔
      IsMinOn (P.spCpNLP pen).obj (P.spCpNLP pen).feasibleSet (xStar, canonicalY s xStar) :=
  P.feasibleSet_spCpNLP pen ▸ isMinOn_spo_iff_isMinOn_spoCp hx (fun _ h ↦ h.coord_nonneg) hpen

/-- Local-minimum equivalence between `(SPO)` and `P.spCpScalarNLP pen`. -/
theorem isLocalMinOn_spo_iff_isLocalMinOn_spCpScalarNLP (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsFeasible xStar) (hpen : IsSparsePenaltyFamily ρ pen s)
    (hf : ContinuousAt P.obj xStar) :
    IsLocalMinOn (spoObj P.obj ρ) P.feasibleSet xStar ↔
      IsLocalMinOn (P.spCpScalarNLP pen).obj (P.spCpScalarNLP pen).feasibleSet
        (xStar, canonicalY s xStar) :=
  P.feasibleSet_spCpScalarNLP pen ▸
    isLocalMinOn_spo_iff_isLocalMinOn_spoCp hx (fun _ h ↦ h.coord_nonneg) hpen hf

/-- Global-minimum equivalence between `(SPO)` and `P.spCpScalarNLP pen`. -/
theorem isMinOn_spo_iff_isMinOn_spCpScalarNLP (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsFeasible xStar) (hpen : IsSparsePenaltyFamily ρ pen s) :
    IsMinOn (spoObj P.obj ρ) P.feasibleSet xStar ↔
      IsMinOn (P.spCpScalarNLP pen).obj (P.spCpScalarNLP pen).feasibleSet
        (xStar, canonicalY s xStar) :=
  P.feasibleSet_spCpScalarNLP pen ▸
    isMinOn_spo_iff_isMinOn_spoCp hx (fun _ h ↦ h.coord_nonneg) hpen
end SparseProgram

/-! ### 7. Concrete `Fin 2` Witness and Section 7.3 Positive-Negative Split Example -/

section Witnesses

private lemma l0Norm_eq_zero_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.l0Norm x = 0 ↔ x = 0 := by
  classical
  rw [EuclideanSpace.l0Norm_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h ↦ by ext i; exact not_not.mp (h (Finset.mem_univ i)), fun h _ _ ↦ by subst h; simp⟩

private lemma l0Norm_smul_of_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.l0Norm (c • x) = EuclideanSpace.l0Norm x := by
  classical rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]; congr 1; ext i; simp [hc]

private lemma l0Norm_fin1_of_ne_zero {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    EuclideanSpace.l0Norm x = 1 := by
  classical
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
  rw [EuclideanSpace.l0Norm_def, show Finset.univ.filter (fun i : Fin 1 ↦ x i ≠ 0) = Finset.univ by
    ext i; fin_cases i; simp [hx0], Finset.card_univ, Fintype.card_fin]

private lemma l0Norm_fin2_of_ne_ne {x : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    EuclideanSpace.l0Norm x = 2 := by
  classical
  rw [EuclideanSpace.l0Norm_def, show Finset.univ.filter (fun i : Fin 2 ↦ x i ≠ 0) = Finset.univ by
    ext i; fin_cases i <;> simp [h0, h1], Finset.card_univ, Fintype.card_fin]

/-- Concrete `Fin 2` witness on `exists_nontrivial_sparseProgram`'s setup ($f(x) = x_0^2 + x_1^2$
on $X = \{x \ge 0 \mid x_0 \le 1/2,\ x_0 + x_1 = 1\}$, $\rho = 1$, `quadPenaltyA 1`): $x^* = (0, 1)$
is the global minimum while $x_{\mathrm{alt}} = (1/2, 1/2)$ is a strictly suboptimal local minimum,
and both transfer across `(SPO)`, `(SPOref)`, and `(SPOcp)` via Theorems 3.3 and 3.4. -/
theorem exists_nontrivial_reformulation_witness :
    ∃ (P : SparseProgram 2 1 1) (xStar xAlt : EuclideanSpace ℝ (Fin 2)),
      let pen : Fin 2 → ℝ → ℝ := fun _ ↦ quadPenaltyA 1
      let s : Fin 2 → ℝ := fun _ ↦ 1
      P.IsFeasible xStar ∧ P.IsFeasible xAlt ∧
      IsMinOn (spoObj P.obj 1) P.feasibleSet xStar ∧
      IsMinOn (P.spRefNLP pen).obj (P.spRefNLP pen).feasibleSet (xStar, canonicalY s xStar) ∧
      IsMinOn (P.spCpNLP pen).obj (P.spCpNLP pen).feasibleSet (xStar, canonicalY s xStar) ∧
      IsLocalMinOn (spoObj P.obj 1) P.feasibleSet xAlt ∧
      IsLocalMinOn (P.spRefNLP pen).obj (P.spRefNLP pen).feasibleSet (xAlt, canonicalY s xAlt) ∧
      IsLocalMinOn (P.spCpNLP pen).obj (P.spCpNLP pen).feasibleSet (xAlt, canonicalY s xAlt) ∧
      ¬ IsMinOn (spoObj P.obj 1) P.feasibleSet xAlt ∧
      ¬ IsMinOn (P.spRefNLP pen).obj (P.spRefNLP pen).feasibleSet (xAlt, canonicalY s xAlt) := by
  classical
  let P : SparseProgram 2 1 1 :=
    ⟨fun x ↦ (x 0) ^ 2 + (x 1) ^ 2, fun _ x ↦ x 0 - 1 / 2, fun _ x ↦ x 0 + x 1 - 1⟩
  let pen : Fin 2 → ℝ → ℝ := fun _ ↦ quadPenaltyA 1
  let s : Fin 2 → ℝ := fun _ ↦ 1
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let xAlt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hpen : IsSparsePenaltyFamily (n := 2) 1 pen s :=
    fun _ ↦ isSparsePenaltyComponent_quadPenaltyA zero_lt_one
  have hxStar : P.IsFeasible xStar := ⟨fun i ↦ by fin_cases i; simp [P, xStar],
    fun j ↦ by fin_cases j; simp [P, xStar], fun k ↦ by fin_cases k <;> simp [xStar]⟩
  have hxAlt : P.IsFeasible xAlt := ⟨fun i ↦ by fin_cases i; simp [P, xAlt],
    fun j ↦ by fin_cases j; simp [P, xAlt]; norm_num, fun k ↦ by fin_cases k <;> simp [xAlt]⟩
  have hobj_cont : Continuous P.obj := by
    change Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 + (x 1) ^ 2)
    have := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous; fun_prop
  have hl0_star : EuclideanSpace.l0Norm xStar = 1 := by
    rw [EuclideanSpace.l0Norm_def, show Finset.univ.filter (fun i : Fin 2 ↦ xStar i ≠ 0) = {1} by
      ext i; fin_cases i <;> simp [xStar], Finset.card_singleton]
  have hl0_alt := l0Norm_fin2_of_ne_ne (x := xAlt) (by simp [xAlt]) (by simp [xAlt])
  have hval_star : spoObj P.obj 1 xStar = 2 := by
    simp only [spoObj_apply, hl0_star, Nat.cast_one, mul_one]
    change (xStar 0) ^ 2 + (xStar 1) ^ 2 + 1 = 2; simp [xStar]; norm_num
  have hval_alt : spoObj P.obj 1 xAlt = 5 / 2 := by
    simp only [spoObj_apply, hl0_alt, Nat.cast_ofNat, one_mul]
    change (xAlt 0) ^ 2 + (xAlt 1) ^ 2 + 2 = 5 / 2; simp [xAlt]; norm_num
  have hmin_star : IsMinOn (spoObj P.obj 1) P.feasibleSet xStar := fun x hx ↦ by
    change spoObj P.obj 1 xStar ≤ spoObj P.obj 1 x
    have hineq : x 0 - 1 / 2 ≤ 0 := hx.ineqCon_nonpos 0
    have heq : x 0 + x 1 - 1 = 0 := hx.eqCon_eq_zero 0
    have hx1_ne : x 1 ≠ 0 := by linarith
    by_cases hx0 : x 0 = 0
    · have hl0_x : EuclideanSpace.l0Norm x = 1 := by
        rw [EuclideanSpace.l0Norm_def, show Finset.univ.filter (fun i : Fin 2 ↦ x i ≠ 0) = {1} by
          ext i; fin_cases i <;> simp [hx0, hx1_ne], Finset.card_singleton]
      rw [hval_star, spoObj_apply, hl0_x, Nat.cast_one, mul_one]
      change 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 + 1; rw [hx0, show x 1 = 1 by linarith]; norm_num
    · rw [hval_star, spoObj_apply, l0Norm_fin2_of_ne_ne hx0 hx1_ne, Nat.cast_ofNat, one_mul]
      change 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 + 2; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hloc_alt : IsLocalMinOn (spoObj P.obj 1) P.feasibleSet xAlt := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [eventually_l0Norm_ge xAlt] with x hge hx
    have heq : x 0 + x 1 - 1 = 0 := hx.eqCon_eq_zero 0
    have hge' : (2 : ℝ) ≤ (EuclideanSpace.l0Norm x : ℝ) := by exact_mod_cast (hl0_alt ▸ hge)
    rw [hval_alt, spoObj_apply]; change 5 / 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 + 1 * ↑x.l0Norm
    nlinarith [sq_nonneg (x 0 - 1 / 2)]
  have hnot_min_alt : ¬ IsMinOn (spoObj P.obj 1) P.feasibleSet xAlt := fun h ↦ by
    have hle : spoObj P.obj 1 xAlt ≤ spoObj P.obj 1 xStar := h hxStar; linarith
  exact ⟨P, xStar, xAlt, hxStar, hxAlt, hmin_star,
    (P.isMinOn_spo_iff_isMinOn_spRefNLP hxStar hpen).mp hmin_star,
    (P.isMinOn_spo_iff_isMinOn_spCpNLP hxStar hpen).mp hmin_star, hloc_alt,
    (P.isLocalMinOn_spo_iff_isLocalMinOn_spRefNLP hxAlt hpen hobj_cont.continuousAt).mp hloc_alt,
    (P.isLocalMinOn_spo_iff_isLocalMinOn_spCpNLP hxAlt hpen hobj_cont.continuousAt).mp hloc_alt,
    hnot_min_alt, fun h ↦ hnot_min_alt ((P.isMinOn_spo_iff_isMinOn_spRefNLP hxAlt hpen).mpr h)⟩

/-- Section 7.3 (L2995--2998): for `x : EuclideanSpace ℝ (Fin 1)`, the unsplit problem
$\min_{x \in \mathbb{R}} x^2 + \|x\|_0$ has `0` as its unique global minimum. -/
theorem isMinOn_sq_add_l0Norm_iff (x : EuclideanSpace ℝ (Fin 1)) :
    IsMinOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 + (EuclideanSpace.l0Norm x : ℝ))
      Set.univ x ↔ x = 0 := by
  refine ⟨fun hmin ↦ by_contra fun hx ↦ ?_, ?_⟩
  · have hle : (x 0) ^ 2 + (EuclideanSpace.l0Norm x : ℝ) ≤
        ((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 + ↑(0 : EuclideanSpace ℝ (Fin 1)).l0Norm :=
      hmin (Set.mem_univ 0)
    rw [l0Norm_fin1_of_ne_zero hx, (l0Norm_eq_zero_iff 0).mpr rfl] at hle
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Nat.cast_zero, add_zero, Nat.cast_one] at hle; nlinarith [sq_nonneg (x 0)]
  · rintro rfl y _
    change ((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 + ↑(0 : EuclideanSpace ℝ (Fin 1)).l0Norm ≤
      (y 0) ^ 2 + (EuclideanSpace.l0Norm y : ℝ)
    rw [(l0Norm_eq_zero_iff 0).mpr rfl]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Nat.cast_zero, add_zero]; positivity

/-- Section 7.3 (L2995--2998): for `x : EuclideanSpace ℝ (Fin 1)`, the unsplit problem
$\min_{x \in \mathbb{R}} x^2 + \|x\|_0$ has `0` as its unique local minimum. -/
theorem isLocalMin_sq_add_l0Norm_iff (x : EuclideanSpace ℝ (Fin 1)) :
    IsLocalMin (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 + (EuclideanSpace.l0Norm x : ℝ)) x ↔
      x = 0 := by
  refine ⟨fun hmin ↦ by_contra fun hx ↦ ?_, fun h ↦ h ▸
    ((isMinOn_sq_add_l0Norm_iff 0).mpr rfl).isLocalMin Filter.univ_mem⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
  have hcont : Continuous (fun t : ℝ ↦ t • x) := by fun_prop
  have htend : Tendsto (fun t : ℝ ↦ t • x) (𝓝 (1 : ℝ)) (𝓝 x) := by
    have hct := hcont.tendsto (1 : ℝ); rwa [one_smul] at hct
  rcases Metric.eventually_nhds_iff.mp (htend.eventually hmin) with ⟨δ, hδ, hball⟩
  let d : ℝ := min (δ / 2) (1 / 2)
  have hd_pos : 0 < d := lt_min (half_pos hδ) (by norm_num)
  let t : ℝ := 1 - d
  have ht_pos : 0 < t := by linarith [min_le_right (δ / 2) (1 / 2)]
  have ht_lt1 : t < 1 := by linarith
  have htdist : dist t 1 < δ := by
    rw [Real.dist_eq, show t - 1 = -d by ring, abs_neg, abs_of_pos hd_pos]
    linarith [min_le_left (δ / 2) (1 / 2)]
  have hle : (x 0) ^ 2 + ↑x.l0Norm ≤ ((t • x) 0) ^ 2 + ↑(t • x).l0Norm := hball htdist
  rw [l0Norm_fin1_of_ne_zero hx, l0Norm_fin1_of_ne_zero (smul_ne_zero ht_pos.ne' hx)] at hle
  simp only [PiLp.smul_apply, smul_eq_mul, Nat.cast_one] at hle
  nlinarith [show t ^ 2 < 1 by nlinarith, mul_pow t (x 0) 2, sq_pos_of_ne_zero hx0]

/-- Section 7.3 (L2999--3003): under the nonnegative split on `{x | 0 ≤ x 0 ∧ 0 ≤ x 1}`,
`0` remains the unique global minimum of $(x^+ - x^-)^2 + \|(x^+, x^-)\|_0$. -/
theorem isMinOn_split_sq_add_l0Norm_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1} ∧
      IsMinOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - y 1) ^ 2 + (EuclideanSpace.l0Norm y : ℝ))
        {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1} x ↔ x = 0 := by
  refine ⟨fun ⟨_, hmin⟩ ↦ by_contra fun hx ↦ ?_, ?_⟩
  · have hle : (x 0 - x 1) ^ 2 + ↑x.l0Norm ≤
        ((0 : EuclideanSpace ℝ (Fin 2)) 0 - (0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 +
          ↑(0 : EuclideanSpace ℝ (Fin 2)).l0Norm := hmin ⟨le_rfl, le_rfl⟩
    have hl0_pos' : (1 : ℝ) ≤ (EuclideanSpace.l0Norm x : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt (l0Norm_eq_zero_iff x).mp hx)
    rw [(l0Norm_eq_zero_iff 0).mpr rfl] at hle
    simp only [PiLp.zero_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Nat.cast_zero, add_zero] at hle; nlinarith [sq_nonneg (x 0 - x 1)]
  · rintro rfl; refine ⟨⟨le_rfl, le_rfl⟩, fun y _ ↦ ?_⟩
    change ((0 : EuclideanSpace ℝ (Fin 2)) 0 - (0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 +
        ↑(0 : EuclideanSpace ℝ (Fin 2)).l0Norm ≤ (y 0 - y 1) ^ 2 + ↑y.l0Norm
    rw [(l0Norm_eq_zero_iff 0).mpr rfl]
    simp only [PiLp.zero_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Nat.cast_zero, add_zero]; positivity

/-- Section 7.3 (L3003--3004, corrected for feasibility $\lambda \ge 0$): every diagonal point
`WithLp.toLp 2 ![lam, lam]` with `0 ≤ lam` is feasible in `{x | 0 ≤ x 0 ∧ 0 ≤ x 1}` and is a
local minimum of $(x^+ - x^-)^2 + \|(x^+, x^-)\|_0$ on `{x | 0 ≤ x 0 ∧ 0 ≤ x 1}` (and when
`0 < lam`, it is a strictly suboptimal spurious local minimum). -/
theorem isLocalMinOn_split_sq_add_l0Norm_of_nonneg {lam : ℝ} (hlam : 0 ≤ lam) :
    WithLp.toLp 2 ![lam, lam] ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1} ∧
      IsLocalMinOn
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - y 1) ^ 2 + (EuclideanSpace.l0Norm y : ℝ))
        {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1} (WithLp.toLp 2 ![lam, lam]) := by
  refine ⟨⟨by simpa using hlam, by simpa using hlam⟩, ?_⟩
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · rw [show (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 by ext i; fin_cases i <;> simp]
    exact ((isMinOn_split_sq_add_l0Norm_iff 0).mpr rfl).2.isLocalMinOn
  · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![lam, lam]
    have hl0 := l0Norm_fin2_of_ne_ne (x := x) (by simpa [x] using hpos.ne')
      (by simpa [x] using hpos.ne')
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [eventually_l0Norm_ge x] with y hge _
    have hge' : (2 : ℝ) ≤ (EuclideanSpace.l0Norm y : ℝ) := by exact_mod_cast (hl0 ▸ hge)
    change (x 0 - x 1) ^ 2 + ↑x.l0Norm ≤ (y 0 - y 1) ^ 2 + ↑y.l0Norm
    rw [show (x 0 - x 1) ^ 2 + (EuclideanSpace.l0Norm x : ℝ) = 2 by rw [hl0]; simp [x]]
    nlinarith [sq_nonneg (y 0 - y 1)]

/-- Exact characterization of feasible local minima of the Section 7.3 split problem on
`{x | 0 ≤ x 0 ∧ 0 ≤ x 1}`: they are precisely the nonnegative diagonal points
`WithLp.toLp 2 ![lam, lam]` (`0 ≤ lam`). -/
theorem isLocalMinOn_split_sq_add_l0Norm_iff (x : EuclideanSpace ℝ (Fin 2)) :
    (x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1} ∧
      IsLocalMinOn
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - y 1) ^ 2 + (EuclideanSpace.l0Norm y : ℝ))
        {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1} x) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ x = WithLp.toLp 2 ![lam, lam] := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ y 0 ∧ 0 ≤ y 1}
  refine ⟨?_, fun ⟨lam, hlam, hxeq⟩ ↦ hxeq ▸ isLocalMinOn_split_sq_add_l0Norm_of_nonneg hlam⟩
  rintro ⟨⟨hx0, hx1⟩, hmin⟩
  by_cases heq : x 0 = x 1
  · exact ⟨x 0, hx0, by ext i; fin_cases i <;> simp [heq]⟩
  · exfalso
    let m : ℝ := (x 0 + x 1) / 2
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if x 0 = 0 ∨ x 1 = 0 then (1 - t) • x
      else WithLp.toLp 2 ![(1 - t) * x 0 + t * m, (1 - t) * x 1 + t * m]
    have hγ_cont : Continuous γ := by dsimp only [γ]; split_ifs <;> fun_prop
    have hγ0 : γ 0 = x := by dsimp only [γ]; split_ifs <;> [simp; (ext i; fin_cases i <;> simp)]
    have hmin' : ∀ᶠ y in 𝓝 x, y ∈ S → (x 0 - x 1) ^ 2 + ↑x.l0Norm ≤ (y 0 - y 1) ^ 2 + ↑y.l0Norm :=
      by rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin; exact hmin
    rcases Metric.eventually_nhds_iff.mp ((hγ0 ▸ hγ_cont.tendsto 0).eventually hmin') with
      ⟨δ, hδ, hball⟩
    let t : ℝ := min (δ / 2) (1 / 2)
    have ht0 : 0 < t := lt_min (half_pos hδ) (by norm_num)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have htdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith [min_le_left (δ / 2) (1 / 2)]
    have h1mt : 0 < 1 - t := by linarith
    have h1mt_sq : (1 - t) ^ 2 < 1 := by nlinarith
    by_cases hor : x 0 = 0 ∨ x 1 = 0
    · have hγt : γ t = (1 - t) • x := by simp [γ, hor]
      have hle := hball htdist (by rw [hγt]; exact ⟨mul_nonneg h1mt.le hx0, mul_nonneg h1mt.le hx1⟩)
      rw [hγt, l0Norm_smul_of_ne_zero h1mt.ne' x] at hle
      simp only [PiLp.smul_apply, smul_eq_mul] at hle
      rw [show (1 - t) * x 0 - (1 - t) * x 1 = (1 - t) * (x 0 - x 1) by ring] at hle
      nlinarith [mul_pow (1 - t) (x 0 - x 1) 2, sq_pos_of_ne_zero (sub_ne_zero.mpr heq)]
    · obtain ⟨h0, h1⟩ := not_or.mp hor
      have hm_pos : 0 < m := by
        dsimp only [m]; linarith [lt_of_le_of_ne hx0 (Ne.symm h0), lt_of_le_of_ne hx1 (Ne.symm h1)]
      have hγt : γ t = WithLp.toLp 2 ![(1 - t) * x 0 + t * m, (1 - t) * x 1 + t * m] := by
        simp [γ, h0, h1]
      have hγt0 : 0 < (γ t) 0 := by rw [hγt]; change 0 < (1 - t) * x 0 + t * m; nlinarith
      have hγt1 : 0 < (γ t) 1 := by rw [hγt]; change 0 < (1 - t) * x 1 + t * m; nlinarith
      have hle := hball htdist ⟨hγt0.le, hγt1.le⟩
      rw [l0Norm_fin2_of_ne_ne h0 h1, l0Norm_fin2_of_ne_ne hγt0.ne' hγt1.ne',
        show (γ t) 0 - (γ t) 1 = (1 - t) * (x 0 - x 1) by rw [hγt]; simp; ring] at hle
      nlinarith [mul_pow (1 - t) (x 0 - x 1) 2, sq_pos_of_ne_zero (sub_ne_zero.mpr heq)]

/-- Feasibility boundary remark for Section 7.3 (L3004): for $\lambda < 0$, $\lambda \cdot (1, 1)$
violates $x^+, x^- \ge 0$. -/
theorem not_mem_nonneg_split_of_neg {lam : ℝ} (hlam : lam < 0) :
    WithLp.toLp 2 ![lam, lam] ∉ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1} := by
  rintro ⟨h0, _⟩; exact hlam.not_ge (by simpa using h0)
end Witnesses

end Papers.arxiv_2312_15706
