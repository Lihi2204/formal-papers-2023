module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masha Naslidnyk, Motonobu Kanagawa, Toni
   Karvonen, Maren Mahsereci, "Comparing Scale Parameter Estimators for Gaussian Process
   Interpolation with the Brownian Motion Prior: Leave-One-Out Cross Validation and Maximum
   Likelihood", arXiv:2307.07466 (v3), https://arxiv.org/abs/2307.07466, DOI:
   https://doi.org/10.1137/23M1586884. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07466.Defs

/-!
# Explicit Brownian Motion Posterior Moments and Closed-Form Scale Estimators

This module formalizes Section 3.1 and Section 7.1 (`\label{sec:explicit-post-mean-cov}`,
`main.tex:1069-1151`) of `arXiv:2307.07466v3`: positive definiteness and explicit tridiagonal
band inverse of the Brownian motion Gram matrix on ordered positive nodes
$0 = x_0 < x_1 < \dots < x_N$, piecewise-linear posterior mean $m_N(x)$ and Brownian-bridge
posterior covariance $k_N(x, x')$, leave-one-out posterior moments $m_{\setminus n}(x_n)$ and
$k_{\setminus n}(x_n)$, and the closed-form difference expressions for
$\hat{\sigma}_{\mathrm{ML}}^2$, $\hat{\sigma}_{\mathrm{CV}}^2$, and
$\hat{\sigma}_{\mathrm{ICV}}^2$.

## Main declarations

* `Papers.arxiv_2307_07466.extPt`, `Papers.arxiv_2307_07466.extStep`: 0-extended node vector
  $x_0 = 0 < x_1 < \dots < x_N$ and step sizes $\Delta x_n$.
* `Papers.arxiv_2307_07466.posDef_gramMatrix_bmKernel`,
  `Papers.arxiv_2307_07466.bmGramInv`,
  `Papers.arxiv_2307_07466.gramMatrix_bmKernel_inv_eq_bmGramInv`: strict positive definiteness
  and explicit tridiagonal inverse of $k(\mathbf{x}, \mathbf{x})$.
* `Papers.arxiv_2307_07466.gpZeroPostMean_bmKernel_interval`,
  `Papers.arxiv_2307_07466.gpZeroPostMean_bmKernel_right`,
  `Papers.arxiv_2307_07466.gpZeroPostCov_bmKernel_same_interval`,
  `Papers.arxiv_2307_07466.gpZeroPostCov_bmKernel_right`,
  `Papers.arxiv_2307_07466.gpZeroPostCov_bmKernel_separated`: explicit posterior mean and
  covariance formulas.
* `Papers.arxiv_2307_07466.cvBoundaryLeft`, `Papers.arxiv_2307_07466.cvBoundaryRight`,
  `Papers.arxiv_2307_07466.cvInteriorSum`,
  `Papers.arxiv_2307_07466.sigmaSqCV_eq_explicit`,
  `Papers.arxiv_2307_07466.sigmaSqICV_eq_cvInteriorSum`,
  `Papers.arxiv_2307_07466.sigmaSqML_eq_explicit`: closed-form ML, LOO-CV, and ICV scale
  parameter formulas.

## Source correspondence

* `main.tex` (`arXiv:2307.07466v3`):
  * Section 3.1 (`main.tex:388-400`) and Section 7.1 (`main.tex:1069-1151`): tridiagonal
    inverse, and Section 7.4 explicit ICV expression.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2307_07466

/-! ### 1. Zero-extended node sequence and Brownian Gram matrix positive definiteness -/

section ExtendedNodes

/-- Zero-extended node tuple $x_0 = 0, x_1, \dots, x_N$ associated with `xs : Fin N → ℝ`. -/
def extPt {N : ℕ} (xs : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  Fin.cases 0 xs k

@[simp]
lemma extPt_zero {N : ℕ} (xs : Fin N → ℝ) : extPt xs 0 = 0 := by rfl

@[simp]
lemma extPt_succ {N : ℕ} (xs : Fin N → ℝ) (i : Fin N) : extPt xs i.succ = xs i := by rfl

@[simp]
lemma extPt_obsPts {N : ℕ} {P : Fin (N + 1) → ℝ} (hP0 : P 0 = 0) :
    extPt (obsPts P) = P := by
  ext k
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · simp [hP0]
  · simp

/-- Extended step size $\Delta x_n = x_{n+1} - x_n$ for `n : Fin N`. -/
def extStep {N : ℕ} (xs : Fin N → ℝ) (n : Fin N) : ℝ :=
  extPt xs n.succ - extPt xs n.castSucc

@[simp]
lemma extStep_apply {N : ℕ} (xs : Fin N → ℝ) (n : Fin N) :
    extStep xs n = extPt xs n.succ - extPt xs n.castSucc := by rfl

lemma extStep_obsPts {N : ℕ} {P : Fin (N + 1) → ℝ} (hP0 : P 0 = 0) (n : Fin N) :
    extStep (obsPts P) n = stepSize P n := by
  simp [extStep_apply, stepSize_apply, extPt_obsPts hP0]

lemma strictMono_extPt {N : ℕ} {xs : Fin N → ℝ} (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) :
    StrictMono (extPt xs) := by
  refine Fin.cases ?_ (fun i ↦ ?_)
  · refine Fin.cases (fun h ↦ absurd h (lt_irrefl 0)) (fun j _ ↦ ?_)
    simpa using hpos j
  · refine Fin.cases (fun h ↦ absurd h (not_lt_of_gt (Fin.succ_pos i))) (fun j hlt ↦ ?_)
    simpa using hmono (Fin.succ_lt_succ_iff.mp hlt)

lemma extStep_pos {N : ℕ} {xs : Fin N → ℝ} (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs)
    (n : Fin N) : 0 < extStep xs n := by
  rw [extStep_apply]
  exact sub_pos.mpr ((strictMono_extPt hpos hmono) Fin.castSucc_lt_succ)

private lemma xs_eq_sum_extStep {N : ℕ} (xs : Fin N → ℝ) (k : Fin N) :
    xs k = ∑ m : Fin N, if m ≤ k then extStep xs m else 0 := by
  have htel : ∀ r : ℕ, (hr : r ≤ N) →
      extPt xs ⟨r, Nat.lt_succ_of_le hr⟩ =
        ∑ m ∈ Finset.range r,
          (if hm : m < N then extStep xs ⟨m, hm⟩ else 0) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hrN : r < N := hr
      rw [Finset.sum_range_succ, ← ih hrN.le]
      simp only [hrN, ↓reduceDIte, extStep_apply]
      have hs : (⟨r, hrN⟩ : Fin N).succ = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := rfl
      have hc : (⟨r, hrN⟩ : Fin N).castSucc = ⟨r, Nat.lt_succ_of_le hrN.le⟩ := rfl
      rw [hs, hc]
      ring
  have h := htel (k.1 + 1) k.2
  have hk_succ : (⟨k.1 + 1, Nat.lt_succ_of_le k.2⟩ : Fin (N + 1)) = k.succ := rfl
  rw [hk_succ, extPt_succ] at h
  let g (m : ℕ) : ℝ :=
    if hm : m < N then (if (⟨m, hm⟩ : Fin N) ≤ k then extStep xs ⟨m, hm⟩ else 0) else 0
  have hg (m : Fin N) : (if m ≤ k then extStep xs m else 0) = g m.1 := by
    dsimp [g]; simp only [m.2, ↓reduceDIte]
  simp_rw [hg]
  rw [Fin.sum_univ_eq_sum_range g, h, ← Finset.sum_subset (Finset.range_mono k.2)]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m < k.1 + 1 := Finset.mem_range.mp hm
    have hmN : m < N := lt_of_lt_of_le hmk k.2
    have hle : (⟨m, hmN⟩ : Fin N) ≤ k := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hmk)
    simp [g, hmN, hle]
  · intro m hm hnot
    have hmN : m < N := Finset.mem_range.mp hm
    have hnle : ¬ ((⟨m, hmN⟩ : Fin N) ≤ k) := by
      simp only [Finset.mem_range, not_lt] at hnot
      exact not_le.mpr (Fin.mk_lt_mk.mpr hnot)
    simp [g, hmN, hnle]

/-- **Strict Positive Definiteness of the Brownian Motion Gram Matrix**:
for any strictly ordered positive nodes $0 < x_1 < \dots < x_N$, `gramMatrix bmKernel xs` is
symmetric positive definite. -/
theorem posDef_gramMatrix_bmKernel {N : ℕ} {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) :
    (gramMatrix bmKernel xs).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.IsSymm.ext fun i j ↦ by
        simp only [gramMatrix_apply, bmKernel_apply, min_comm]))
    fun v hv ↦ ?_
  simp only [star_trivial]
  let tailSum (m : Fin N) : ℝ := ∑ i : Fin N, if m ≤ i then v i else 0
  have hquad : v ⬝ᵥ (gramMatrix bmKernel xs *ᵥ v) =
      ∑ m : Fin N, extStep xs m * (tailSum m) ^ 2 := by
    have hmin (i j : Fin N) : min (xs i) (xs j) = xs (min i j) := hmono.monotone.map_min.symm
    calc v ⬝ᵥ (gramMatrix bmKernel xs *ᵥ v)
        = ∑ i : Fin N, ∑ j : Fin N, v i * v j * min (xs i) (xs j) := by
            simp only [dotProduct, Matrix.mulVec, gramMatrix_apply, bmKernel_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ m : Fin N,
            (if m ≤ min i j then extStep xs m * (v i * v j) else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hmin, xs_eq_sum_extStep xs (min i j), Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            split_ifs <;> ring
      _ = ∑ m : Fin N, extStep xs m * (tailSum m) ^ 2 := by
            trans (∑ m : Fin N, ∑ i : Fin N, ∑ j : Fin N,
              if m ≤ min i j then extStep xs m * (v i * v j) else 0)
            · calc (∑ i : Fin N, ∑ j : Fin N, ∑ m : Fin N,
                  if m ≤ min i j then extStep xs m * (v i * v j) else 0)
                = ∑ i : Fin N, ∑ m : Fin N, ∑ j : Fin N,
                    if m ≤ min i j then extStep xs m * (v i * v j) else 0 :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = ∑ m : Fin N, ∑ i : Fin N, ∑ j : Fin N,
                    if m ≤ min i j then extStep xs m * (v i * v j) else 0 := Finset.sum_comm
            · refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp only [tailSum, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [le_min_iff]
              by_cases hmi : m ≤ i <;> by_cases hmj : m ≤ j <;>
                simp only [hmi, hmj, and_self, and_false, false_and, ↓reduceIte] <;> ring
  rw [hquad]
  have hexists_ne : ∃ m : Fin N, tailSum m ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hv
    ext m
    simp only [Pi.zero_apply]
    have hm0 := h_all m
    by_cases hm1 : m.1 + 1 < N
    · have hnext := h_all ⟨m.1 + 1, hm1⟩
      have hdiff : tailSum m - tailSum ⟨m.1 + 1, hm1⟩ = v m := by
        dsimp [tailSum]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m]
        · have hnot : ¬ (⟨m.1 + 1, hm1⟩ : Fin N) ≤ m :=
            not_le.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m.1))
          simp [hnot]
        · intro i _ him
          by_cases hmi : m ≤ i
          · have hne_val : m.1 ≠ i.1 := fun hv_eq ↦ him (Fin.ext hv_eq.symm)
            have hm1i : (⟨m.1 + 1, hm1⟩ : Fin N) ≤ i :=
              Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (lt_of_le_of_ne (Fin.mk_le_mk.mp hmi) hne_val))
            simp [hmi, hm1i]
          · have hm1i : ¬ ((⟨m.1 + 1, hm1⟩ : Fin N) ≤ i) :=
              fun h ↦ hmi ((Fin.mk_le_mk.mpr (Nat.le_succ m.1)).trans h)
            simp [hmi, hm1i]
        · intro h; exact absurd (Finset.mem_univ m) h
      linarith
    · have hd : tailSum m = v m := by
        dsimp [tailSum]
        rw [Finset.sum_eq_single m]
        · simp
        · intro i _ him
          have hnot : ¬ (m ≤ i) := by
            intro hle
            have : i.1 < N := i.2
            have : m.1 = i.1 := by omega
            exact him (Fin.ext this.symm)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ m) h
      linarith
  obtain ⟨m₀, hm₀⟩ := hexists_ne
  exact Finset.sum_pos'
    (fun m _ ↦ mul_nonneg (extStep_pos hpos hmono m).le (sq_nonneg _))
    ⟨m₀, Finset.mem_univ m₀,
      mul_pos (extStep_pos hpos hmono m₀) (sq_pos_of_ne_zero hm₀)⟩

/-! ### 2. Explicit tridiagonal band inverse -/

/-- Explicit tridiagonal inverse matrix $k(\mathbf{x}, \mathbf{x})^{-1}$ of the Brownian motion
Gram matrix. -/
noncomputable def bmGramInv {N : ℕ} (xs : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      if hi : i.1 + 1 < N then
        1 / extStep xs i + 1 / extStep xs ⟨i.1 + 1, hi⟩
      else
        1 / extStep xs i
    else if j.1 = i.1 + 1 then
      -1 / extStep xs j
    else if i.1 = j.1 + 1 then
      -1 / extStep xs i
    else 0

private lemma bmGramInv_mulVec_eq {N : ℕ} (xs : Fin N → ℝ) (y : Fin N → ℝ) (i : Fin N) :
    let z : Fin N → ℝ := fun m ↦
      (y m - if hm : 0 < m.1 then y ⟨m.1 - 1, by omega⟩ else 0) / extStep xs m
    (bmGramInv xs *ᵥ y) i = z i - if hi : i.1 + 1 < N then z ⟨i.1 + 1, hi⟩ else 0 := by
  intro z
  rw [Matrix.mulVec, dotProduct]
  have hterm (j : Fin N) : bmGramInv xs i j * y j =
      (if j = i then
        (if hi : i.1 + 1 < N then 1 / extStep xs i + 1 / extStep xs ⟨i.1 + 1, hi⟩
          else 1 / extStep xs i) * y i
      else 0) +
      (if j.1 = i.1 + 1 then (-1 / extStep xs j) * y j else 0) +
      (if i.1 = j.1 + 1 then (-1 / extStep xs i) * y j else 0) := by
    dsimp [bmGramInv]
    by_cases hij : i = j
    · subst hij
      have h1 : ¬ (i.1 = i.1 + 1) := by omega
      simp only [↓reduceIte, h1, add_zero]
    · have hji : j ≠ i := Ne.symm hij
      by_cases hj1 : j.1 = i.1 + 1
      · have hnot2 : ¬ (i.1 = i.1 + 1 + 1) := by omega
        simp only [hij, hji, hj1, hnot2, ↓reduceIte, zero_add, add_zero]
      · by_cases hi1 : i.1 = j.1 + 1
        · have hnot2 : ¬ (j.1 = j.1 + 1 + 1) := by omega
          simp only [hij, hji, hi1, hnot2, ↓reduceIte, zero_add]
        · simp only [hij, hji, hj1, hi1, ↓reduceIte, zero_mul, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin N, if j = i then
      (if hi : i.1 + 1 < N then 1 / extStep xs i + 1 / extStep xs ⟨i.1 + 1, hi⟩
        else 1 / extStep xs i) * y i else 0) =
      (if hi : i.1 + 1 < N then 1 / extStep xs i + 1 / extStep xs ⟨i.1 + 1, hi⟩
        else 1 / extStep xs i) * y i := by simp
  have hs2 : (∑ j : Fin N, if j.1 = i.1 + 1 then (-1 / extStep xs j) * y j else 0) =
      if hi : i.1 + 1 < N then (-1 / extStep xs ⟨i.1 + 1, hi⟩) * y ⟨i.1 + 1, hi⟩ else 0 := by
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
      · simp
      · intro j _ hne
        have hval : j.1 ≠ i.1 + 1 := fun hv ↦ hne (Fin.ext hv)
        simp [hval]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hval : j.1 ≠ i.1 + 1 := by have := j.2; omega
      simp [hval]
  have hs3 : (∑ j : Fin N, if i.1 = j.1 + 1 then (-1 / extStep xs i) * y j else 0) =
      if hm : 0 < i.1 then (-1 / extStep xs i) * y ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with hm
    · let iprev : Fin N := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single iprev]
      · have heq : i.1 = iprev.1 + 1 := by dsimp [iprev]; omega
        simp only [heq, ↓reduceIte]; rfl
      · intro j _ hne
        have hval : i.1 ≠ j.1 + 1 := fun hv ↦ hne (Fin.ext (by dsimp [iprev]; omega))
        simp [hval]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hval : i.1 ≠ j.1 + 1 := by omega
      simp [hval]
  rw [hs1, hs2, hs3]
  dsimp [z]
  by_cases hi : i.1 + 1 < N <;> by_cases hm : 0 < i.1
  · simp only [hi, hm, ↓reduceDIte]; ring
  · simp only [hi, hm, ↓reduceDIte]; ring
  · simp only [hi, hm, ↓reduceDIte]; ring
  · simp only [hi, hm, ↓reduceDIte]; ring

/-- **Explicit Tridiagonal Inverse of the Brownian Gram Matrix**:
`(gramMatrix bmKernel xs)⁻¹ = bmGramInv xs` whenever `0 < x_1 < \dots < x_N`. -/
theorem gramMatrix_bmKernel_inv_eq_bmGramInv {N : ℕ} {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) :
    gramMatrix bmKernel xs * bmGramInv xs = 1 ∧
      (gramMatrix bmKernel xs)⁻¹ = bmGramInv xs := by
  have hmulVec (y : Fin N → ℝ) : gramMatrix bmKernel xs *ᵥ (bmGramInv xs *ᵥ y) = y := by
    let z : Fin N → ℝ := fun m ↦
      (y m - if hm : 0 < m.1 then y ⟨m.1 - 1, by omega⟩ else 0) / extStep xs m
    have htail (m : Fin N) : ∑ i : Fin N, (if m ≤ i then (bmGramInv xs *ᵥ y) i else 0) = z m := by
      have htel : ∀ r : ℕ, (hr : r ≤ N) →
          ∑ k ∈ Finset.Ico m.1 r,
            (if hk : k < N then (bmGramInv xs *ᵥ y) ⟨k, hk⟩ else 0) =
          (if m.1 < r then z m - (if hrN : r < N then z ⟨r, hrN⟩ else 0) else 0) := by
        intro r hr
        induction r with
        | zero => simp
        | succ r ih =>
          have hrN : r < N := hr
          by_cases hmr : m.1 ≤ r
          · rw [Finset.sum_Ico_succ_top hmr, ih hrN.le]
            simp only [hrN, ↓reduceDIte]
            rw [bmGramInv_mulVec_eq]
            by_cases hlt : m.1 < r
            · have hlt1 : m.1 < r + 1 := Nat.lt_succ_of_lt hlt
              simp only [hlt, hlt1, ↓reduceIte]
              by_cases hr1 : r + 1 < N
              · simp only [hr1, ↓reduceDIte, z, Nat.add_sub_cancel]
                ring
              · simp only [hr1, ↓reduceDIte, z]
                ring
            · have heq : r = m.1 := by omega
              subst heq
              simp only [lt_irrefl, ↓reduceIte, zero_add, Nat.lt_succ_self]
              by_cases hr1 : m.1 + 1 < N
              · simp only [hr1, ↓reduceDIte, z, Nat.add_sub_cancel, Fin.eta]
              · simp only [hr1, ↓reduceDIte, z]
          · have hempty : Finset.Ico m.1 (r + 1) = ∅ := Finset.Ico_eq_empty (by omega)
            have hnlt : ¬ (m.1 < r + 1) := by omega
            simp [hempty, hnlt]
      have hN := htel N le_rfl
      simp only [m.2, ↓reduceIte, lt_irrefl, ↓reduceDIte, sub_zero] at hN
      let g1 (k : ℕ) : ℝ :=
        if hk : k < N then (if m ≤ ⟨k, hk⟩ then (bmGramInv xs *ᵥ y) ⟨k, hk⟩ else 0) else 0
      have hg1 (i : Fin N) : (if m ≤ i then (bmGramInv xs *ᵥ y) i else 0) = g1 i.1 := by
        simp [g1, i.2]
      simp_rw [hg1]
      rw [Fin.sum_univ_eq_sum_range g1, ← hN]
      have hsub : Finset.Ico m.1 N ⊆ Finset.range N := fun k hk ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkI := Finset.mem_Ico.mp hk
        have hle : m ≤ ⟨k, hkI.2⟩ := Fin.mk_le_mk.mpr hkI.1
        simp [g1, hkI.2, hle]
      · intro k hk hnot
        have hkN : k < N := Finset.mem_range.mp hk
        have hnle : ¬ (m ≤ ⟨k, hkN⟩) := fun hle ↦
          hnot (Finset.mem_Ico.mpr ⟨Fin.mk_le_mk.mp hle, hkN⟩)
        simp [g1, hkN, hnle]
    ext k
    have hmin (j : Fin N) : min (xs k) (xs j) = xs (min k j) := hmono.monotone.map_min.symm
    calc (gramMatrix bmKernel xs *ᵥ (bmGramInv xs *ᵥ y)) k
        = ∑ i : Fin N, min (xs k) (xs i) * (bmGramInv xs *ᵥ y) i := by
            simp [Matrix.mulVec, dotProduct]
      _ = ∑ i : Fin N, ∑ m : Fin N,
            (if m ≤ min k i then extStep xs m * (bmGramInv xs *ᵥ y) i else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hmin, xs_eq_sum_extStep xs (min k i), Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            split_ifs <;> ring
      _ = ∑ m : Fin N, (if m ≤ k then extStep xs m * z m else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases hmk : m ≤ k
            · simp only [hmk, le_min_iff, true_and, ↓reduceIte]
              rw [← htail m, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> ring
            · simp [hmk, le_min_iff]
      _ = ∑ m : Fin N,
            (if m ≤ k then (y m - if hm : 0 < m.1 then y ⟨m.1 - 1, by omega⟩ else 0) else 0) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases hmk : m ≤ k
            · simp only [hmk, ↓reduceIte]
              dsimp only [z]
              exact mul_div_cancel₀ _ (extStep_pos hpos hmono m).ne'
            · simp only [hmk, ↓reduceIte]
      _ = y k := by
            have hpref : ∀ r : ℕ, (hr : r < N) →
                ∑ m ∈ Finset.range (r + 1),
                  (if hm : m < N then
                    (y ⟨m, hm⟩ - if hm0 : 0 < m then y ⟨m - 1, by omega⟩ else 0) else 0) =
                y ⟨r, hr⟩ := by
              intro r hr
              induction r with
              | zero => simp [hr]
              | succ r ih =>
                have hrN : r < N := Nat.lt_of_succ_lt hr
                have hpos_r : 0 < r + 1 := Nat.succ_pos r
                rw [Finset.sum_range_succ, ih hrN]
                simp only [hr, hpos_r, ↓reduceDIte, Nat.add_sub_cancel]
                ring
            let g2 (m : ℕ) : ℝ :=
              if hm : m < N then
                (if (⟨m, hm⟩ : Fin N) ≤ k then
                  (y ⟨m, hm⟩ - if hm0 : 0 < m then y ⟨m - 1, by omega⟩ else 0) else 0) else 0
            have hg2 (m : Fin N) :
                (if m ≤ k then (y m - if hm : 0 < m.1 then y ⟨m.1 - 1, by omega⟩ else 0)
                  else 0) = g2 m.1 := by
              simp [g2, m.2]
            simp_rw [hg2]
            rw [Fin.sum_univ_eq_sum_range g2, ← hpref k.1 k.2,
              ← Finset.sum_subset (Finset.range_mono k.2)]
            · refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hmk : m < k.1 + 1 := Finset.mem_range.mp hm
              have hmN : m < N := lt_of_lt_of_le hmk k.2
              have hle : (⟨m, hmN⟩ : Fin N) ≤ k := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hmk)
              simp [g2, hmN, hle]
            · intro m hm hnot
              have hm_lt : m < N := Finset.mem_range.mp hm
              have hgt : k.1 + 1 ≤ m := by
                simp only [Finset.mem_range, not_lt] at hnot
                exact hnot
              have hnle : ¬ ((⟨m, hm_lt⟩ : Fin N) ≤ k) := not_le.mpr (Fin.mk_lt_mk.mpr hgt)
              simp [g2, hm_lt, hnle]
  have hmul : gramMatrix bmKernel xs * bmGramInv xs = 1 := by
    ext i j
    have hcol := congr_fun (hmulVec (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply] at hcol
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hcol
  refine ⟨hmul, ?_⟩
  have hPD := posDef_gramMatrix_bmKernel hpos hmono
  calc (gramMatrix bmKernel xs)⁻¹
      = (gramMatrix bmKernel xs)⁻¹ * (gramMatrix bmKernel xs * bmGramInv xs) := by
          rw [hmul, Matrix.mul_one]
    _ = ((gramMatrix bmKernel xs)⁻¹ * gramMatrix bmKernel xs) * bmGramInv xs := by
          rw [Matrix.mul_assoc]
    _ = bmGramInv xs := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPD.det_pos.ne'), Matrix.one_mul]

/-! ### 3. Explicit posterior mean and covariance -/

/-- Exact weight vector $k(\mathbf{x}, \mathbf{x})^{-1} k(x, \mathbf{x})$ on subinterval
`[extPt xs n.castSucc, extPt xs n.succ]` (`1 ≤ n ≤ N` in 1-based paper indexing). -/
private lemma extPt_castSucc_of_pos {N : ℕ} (xs : Fin N → ℝ) {n : Fin N} (hn : 0 < n.1) :
    extPt xs n.castSucc = xs ⟨n.1 - 1, by omega⟩ := by
  have hc : n.castSucc = (⟨n.1 - 1, by omega⟩ : Fin N).succ := Fin.ext (by dsimp; omega)
  rw [hc, extPt_succ]

private lemma extPt_castSucc_of_not_pos {N : ℕ} (xs : Fin N → ℝ) {n : Fin N} (hn : ¬ 0 < n.1) :
    extPt xs n.castSucc = 0 := by
  have hc : n.castSucc = 0 := Fin.ext (by simp; omega)
  rw [hc, extPt_zero]

private noncomputable def bmIntervalWeights {N : ℕ} (xs : Fin N → ℝ) (n : Fin N) (x : ℝ) :
    Fin N → ℝ :=
  if hn : 0 < n.1 then
    ((xs n - x) / extStep xs n) • Pi.single ⟨n.1 - 1, by omega⟩ 1 +
      ((x - xs ⟨n.1 - 1, by omega⟩) / extStep xs n) • Pi.single n 1
  else
    (x / xs n) • Pi.single n 1

private lemma dotProduct_bmIntervalWeights {N : ℕ} (xs : Fin N → ℝ) (n : Fin N) (x : ℝ)
    (v : Fin N → ℝ) :
    bmIntervalWeights xs n x ⬝ᵥ v =
      if hn : 0 < n.1 then
        ((xs n - x) / extStep xs n) * v ⟨n.1 - 1, by omega⟩ +
          ((x - xs ⟨n.1 - 1, by omega⟩) / extStep xs n) * v n
      else
        (x / xs n) * v n := by
  dsimp [bmIntervalWeights]
  split_ifs with hn <;> simp

private lemma gramMatrix_bmKernel_mulVec_intervalWeights {N : ℕ} {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) (n : Fin N) {x : ℝ}
    (hxL : extPt xs n.castSucc ≤ x) (hxR : x ≤ extPt xs n.succ) :
    gramMatrix bmKernel xs *ᵥ bmIntervalWeights xs n x = crossCovVec bmKernel xs x := by
  have hΔ : 0 < extStep xs n := extStep_pos hpos hmono n
  ext j
  dsimp [bmIntervalWeights]
  split_ifs with hn
  · let nPrev : Fin N := ⟨n.1 - 1, by omega⟩
    have hxL_eq : extPt xs n.castSucc = xs nPrev := extPt_castSucc_of_pos xs hn
    have hΔ_eq : extStep xs n = xs n - xs nPrev := by simp [extStep, hxL_eq]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, gramMatrix_apply,
      bmKernel_apply, crossCovVec_apply]
    change (xs n - x) / extStep xs n * min (xs j) (xs nPrev) +
      (x - xs nPrev) / extStep xs n * min (xs j) (xs n) = min x (xs j)
    by_cases hjn : j ≤ nPrev
    · have hj_le_n : j ≤ n := hjn.trans (Fin.mk_le_mk.mpr (by omega))
      have hj_le_x : xs j ≤ x := (hmono.monotone hjn).trans (hxL_eq ▸ hxL)
      rw [min_eq_left (hmono.monotone hjn), min_eq_left (hmono.monotone hj_le_n),
        min_eq_right hj_le_x, hΔ_eq]
      field_simp [hΔ.ne' |> fun h ↦ by rwa [hΔ_eq] at h]
      ring
    · have hgt : n ≤ j := Fin.mk_le_mk.mpr (by
        have : ¬ (j.1 ≤ n.1 - 1) := fun h ↦ hjn (Fin.mk_le_mk.mpr h)
        omega)
      have hnPrev_lt : nPrev ≤ j := (Fin.mk_le_mk.mpr (by omega)).trans hgt
      have hx_le_j : x ≤ xs j := (extPt_succ xs n ▸ hxR).trans (hmono.monotone hgt)
      rw [min_eq_right (hmono.monotone hnPrev_lt), min_eq_right (hmono.monotone hgt),
        min_eq_left hx_le_j, hΔ_eq]
      field_simp [hΔ.ne' |> fun h ↦ by rwa [hΔ_eq] at h]
      ring
  · have hn_val0 : n.1 = 0 := by omega
    have hcast0 : extPt xs n.castSucc = 0 := by
      have hc0 : n.castSucc = 0 := Fin.ext hn_val0
      rw [hc0, extPt_zero]
    have hx_le_n : x ≤ xs n := by simpa using hxR
    rw [Matrix.mulVec_smul, Matrix.mulVec_single_one]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, gramMatrix_apply, bmKernel_apply,
      crossCovVec_apply]
    have hn_le_j : xs n ≤ xs j := hmono.monotone (Fin.mk_le_mk.mpr (by omega))
    rw [min_eq_right hn_le_j, min_eq_left (hx_le_n.trans hn_le_j),
      div_mul_cancel₀ _ (hpos n).ne']

private lemma inv_gramMatrix_bmKernel_mulVec_interval {N : ℕ} {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) (n : Fin N) {x : ℝ}
    (hxL : extPt xs n.castSucc ≤ x) (hxR : x ≤ extPt xs n.succ) :
    (gramMatrix bmKernel xs)⁻¹ *ᵥ crossCovVec bmKernel xs x = bmIntervalWeights xs n x := by
  have hPD := posDef_gramMatrix_bmKernel hpos hmono
  rw [← gramMatrix_bmKernel_mulVec_intervalWeights hpos hmono n hxL hxR,
    Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPD.det_pos.ne'), Matrix.one_mulVec]

private lemma inv_gramMatrix_bmKernel_mulVec_right {N : ℕ} (hN : 1 ≤ N) {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) {x : ℝ}
    (hx : xs ⟨N - 1, by omega⟩ ≤ x) :
    (gramMatrix bmKernel xs)⁻¹ *ᵥ crossCovVec bmKernel xs x =
      Pi.single ⟨N - 1, by omega⟩ 1 := by
  have hPD := posDef_gramMatrix_bmKernel hpos hmono
  have hmul : gramMatrix bmKernel xs *ᵥ Pi.single ⟨N - 1, by omega⟩ 1 =
      crossCovVec bmKernel xs x := by
    ext j
    rw [Matrix.mulVec_single_one]
    simp only [Matrix.col_apply, gramMatrix_apply, bmKernel_apply, crossCovVec_apply]
    have hj_le : xs j ≤ xs ⟨N - 1, by omega⟩ :=
      hmono.monotone (Fin.mk_le_mk.mpr (by have := j.2; omega))
    rw [min_eq_left hj_le, min_eq_right (hj_le.trans hx)]
  rw [← hmul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPD.det_pos.ne'), Matrix.one_mulVec]

private lemma dotProduct_inv_gramMatrix_bmKernel_mulVec {N : ℕ} {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) (u v : Fin N → ℝ) :
    u ⬝ᵥ ((gramMatrix bmKernel xs)⁻¹ *ᵥ v) = ((gramMatrix bmKernel xs)⁻¹ *ᵥ u) ⬝ᵥ v := by
  have hsymm : (gramMatrix bmKernel xs)⁻¹.IsSymm :=
    (Matrix.isHermitian_iff_isSymm.mp (posDef_gramMatrix_bmKernel hpos hmono).1).inv
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij := Matrix.IsSymm.apply hsymm j i
  change (gramMatrix bmKernel xs)⁻¹ i j = (gramMatrix bmKernel xs)⁻¹ j i at hij
  rw [hij]
  ring

/-- **Explicit Piecewise-Linear Posterior Mean on `[x_{n-1}, x_n]`**:
for `x ∈ [extPt xs n.castSucc, extPt xs n.succ]`
and `f 0 = 0`, $m_N(x) = [(x_n - x) f(x_{n-1}) + (x - x_{n-1}) f(x_n)] / (x_n - x_{n-1})$. -/
theorem gpZeroPostMean_bmKernel_interval {N : ℕ} {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) (n : Fin N) {x : ℝ}
    (hxL : extPt xs n.castSucc ≤ x) (hxR : x ≤ extPt xs n.succ)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    gpZeroPostMean bmKernel xs f x =
      ((extPt xs n.succ - x) * f (extPt xs n.castSucc) +
        (x - extPt xs n.castSucc) * f (extPt xs n.succ)) / extStep xs n := by
  rw [gpZeroPostMean_def, dotProduct_inv_gramMatrix_bmKernel_mulVec hpos hmono,
    inv_gramMatrix_bmKernel_mulVec_interval hpos hmono n hxL hxR, dotProduct_bmIntervalWeights]
  split_ifs with hn
  · rw [extPt_castSucc_of_pos xs hn, extPt_succ, Function.comp_apply, Function.comp_apply]
    ring
  · rw [extPt_castSucc_of_not_pos xs hn, extStep_apply, extPt_castSucc_of_not_pos xs hn,
      extPt_succ, Function.comp_apply, hf0, mul_zero, zero_add, sub_zero]
    ring

/-- Without assuming `f 0 = 0`, on `[0, x_1]` (`n = 0`), `gpZeroPostMean bmKernel xs f x =
(x / x_1) * f(x_1)`. -/
theorem gpZeroPostMean_bmKernel_first {N : ℕ} (hN : 1 ≤ N) {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ xs ⟨0, hN⟩) (f : ℝ → ℝ) :
    gpZeroPostMean bmKernel xs f x = (x / xs ⟨0, hN⟩) * f (xs ⟨0, hN⟩) := by
  let n0 : Fin N := ⟨0, hN⟩
  have hxL : extPt xs n0.castSucc ≤ x := by simpa [n0] using hx0
  have hxR : x ≤ extPt xs n0.succ := by
    have hs0 : extPt xs n0.succ = xs ⟨0, hN⟩ := extPt_succ xs n0
    rwa [hs0]
  rw [gpZeroPostMean_def, dotProduct_inv_gramMatrix_bmKernel_mulVec hpos hmono,
    inv_gramMatrix_bmKernel_mulVec_interval hpos hmono n0 hxL hxR, dotProduct_comm]
  simp [bmIntervalWeights, n0, dotProduct_smul, dotProduct_single]

/-- **Explicit Posterior Mean on `[x_N, ∞)`**:
for $x \ge x_N$, $m_N(x) = f(x_N)$. -/
theorem gpZeroPostMean_bmKernel_right {N : ℕ} (hN : 1 ≤ N) {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) {x : ℝ}
    (hx : xs ⟨N - 1, by omega⟩ ≤ x) (f : ℝ → ℝ) :
    gpZeroPostMean bmKernel xs f x = f (xs ⟨N - 1, by omega⟩) := by
  rw [gpZeroPostMean_def, dotProduct_inv_gramMatrix_bmKernel_mulVec hpos hmono,
    inv_gramMatrix_bmKernel_mulVec_right hN hpos hmono hx, dotProduct_comm]
  simp [dotProduct_single]

/-- **Explicit Brownian-Bridge Posterior Covariance on `[x_{n-1}, x_n]`**:
for $x_{n-1} \le x \le x' \le x_n$,
$k_N(x, x') = (x_n - x')(x - x_{n-1}) / (x_n - x_{n-1})$. -/
theorem gpZeroPostCov_bmKernel_same_interval {N : ℕ} {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) (n : Fin N) {x x' : ℝ}
    (hxL : extPt xs n.castSucc ≤ x) (hxx' : x ≤ x') (hx'R : x' ≤ extPt xs n.succ) :
    gpZeroPostCov bmKernel xs x x' =
      ((extPt xs n.succ - x') * (x - extPt xs n.castSucc)) / extStep xs n := by
  have hΔ : 0 < extStep xs n := extStep_pos hpos hmono n
  rw [gpZeroPostCov_def, inv_gramMatrix_bmKernel_mulVec_interval hpos hmono n
    (hxL.trans hxx') hx'R, dotProduct_comm, dotProduct_bmIntervalWeights]
  split_ifs with hn
  · have hxL_eq := extPt_castSucc_of_pos xs hn
    have hΔ_eq : extStep xs n = xs n - xs ⟨n.1 - 1, by omega⟩ := by simp [extStep, hxL_eq]
    simp only [crossCovVec_apply, bmKernel_apply, hxL_eq, extPt_succ]
    rw [min_eq_left hxx', min_eq_right (hxL_eq ▸ hxL),
      min_eq_left (hxx'.trans (extPt_succ xs n ▸ hx'R)), hΔ_eq]
    field_simp [hΔ.ne' |> fun h ↦ by rwa [hΔ_eq] at h]
    ring
  · have hc0 := extPt_castSucc_of_not_pos xs hn
    have hx_le : x ≤ xs n := hxx'.trans (by simpa [hc0] using hx'R)
    simp only [crossCovVec_apply, bmKernel_apply, extStep_apply, hc0, extPt_succ, sub_zero]
    rw [min_eq_left hxx', min_eq_left hx_le]
    field_simp [(hpos n).ne']

/-- **Explicit Posterior Covariance Beyond $x_N$**:
for $x_N \le x \le x'$, $k_N(x, x') = x - x_N$. -/
theorem gpZeroPostCov_bmKernel_right {N : ℕ} (hN : 1 ≤ N) {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) {x x' : ℝ}
    (hx : xs ⟨N - 1, by omega⟩ ≤ x) (hxx' : x ≤ x') :
    gpZeroPostCov bmKernel xs x x' = x - xs ⟨N - 1, by omega⟩ := by
  rw [gpZeroPostCov_def, inv_gramMatrix_bmKernel_mulVec_right hN hpos hmono (hx.trans hxx')]
  simp only [dotProduct_single, mul_one, crossCovVec_apply, bmKernel_apply]
  rw [min_eq_left hxx', min_eq_right hx]

/-- **Vanishing Posterior Covariance Across Grid Points**:
if $x \le x_m \le x'$ for some observed point $x_m$, then
$k_N(x, x') = 0$. -/
theorem gpZeroPostCov_bmKernel_separated {N : ℕ} (hN : 1 ≤ N) {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) (m : Fin N) {x x' : ℝ}
    (hxm : x ≤ xs m) (hmx' : xs m ≤ x') :
    gpZeroPostCov bmKernel xs x x' = 0 := by
  have hxx' : x ≤ x' := hxm.trans hmx'
  by_cases hright : xs ⟨N - 1, by omega⟩ ≤ x'
  · rw [gpZeroPostCov_def, inv_gramMatrix_bmKernel_mulVec_right hN hpos hmono hright]
    simp only [dotProduct_single, mul_one, crossCovVec_apply, bmKernel_apply]
    have hx_last : x ≤ xs ⟨N - 1, by omega⟩ :=
      hxm.trans (hmono.monotone (Fin.mk_le_mk.mpr (by have := m.2; omega)))
    rw [min_eq_left hxx', min_eq_left hx_last, sub_self]
  · push Not at hright
    -- Choose the largest index `k` with `xs k ≤ x'`, so `m ≤ k` and `k.1 + 1 < N` and
    -- `x' ≤ xs ⟨k.1 + 1, _⟩`!
    let S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ xs k ≤ x')
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmx'⟩
    let k : Fin N := S.max' ⟨m, hmS⟩
    have hk_mem : k ∈ S := Finset.max'_mem S ⟨m, hmS⟩
    have hmk : m ≤ k := Finset.le_max' S m hmS
    have hxk_le : xs k ≤ x' := (Finset.mem_filter.mp hk_mem).2
    have hk1_lt : k.1 + 1 < N := by
      by_contra hge
      have hk_lt : k.1 < N := k.2
      have hkeq : k = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact not_le.mpr hright (hkeq ▸ hxk_le)
    let n : Fin N := ⟨k.1 + 1, hk1_lt⟩
    have hx'_lt : x' < xs n := by
      by_contra hle
      push Not at hle
      have hnS : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ n, hle⟩
      have hnk : n ≤ k := Finset.le_max' S n hnS
      have hnk_val : k.1 + 1 ≤ k.1 := Fin.mk_le_mk.mp hnk
      omega
    have hxL : extPt xs n.castSucc ≤ x' := by
      have hc : n.castSucc = k.succ := Fin.ext rfl
      simpa [hc] using hxk_le
    have hxR : x' ≤ extPt xs n.succ := hx'_lt.le
    rw [gpZeroPostCov_def, inv_gramMatrix_bmKernel_mulVec_interval hpos hmono n hxL hxR]
    have hn_pos : 0 < n.1 := Nat.succ_pos k.1
    have hΔ : 0 < extStep xs n := extStep_pos hpos hmono n
    dsimp [bmIntervalWeights]
    simp only [hn_pos, ↓reduceDIte]
    have hprev_eq : (⟨n.1 - 1, by omega⟩ : Fin N) = k := Fin.ext rfl
    simp only [hprev_eq, dotProduct_add, dotProduct_smul, dotProduct_single, mul_one,
      crossCovVec_apply, bmKernel_apply, smul_eq_mul]
    have hxk : x ≤ xs k := hxm.trans (hmono.monotone hmk)
    have hxn : x ≤ xs n := hxk.trans (hmono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k.1)))
    have hΔ_eq : extStep xs n = xs n - xs k := by
      have hc : n.castSucc = k.succ := Fin.ext rfl
      simp [extStep, hc]
    rw [min_eq_left hxx', min_eq_left hxk, min_eq_left hxn, hΔ_eq]
    field_simp [hΔ.ne' |> fun h ↦ by rwa [hΔ_eq] at h]
    ring

/-- Explicit diagonal posterior variance $k_N(x) = (x_n - x)(x - x_{n-1}) / (x_n - x_{n-1})$ on
`[x_{n-1}, x_n]`. -/
theorem gpZeroPostVar_bmKernel_interval {N : ℕ} {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) (n : Fin N) {x : ℝ}
    (hxL : extPt xs n.castSucc ≤ x) (hxR : x ≤ extPt xs n.succ) :
    gpZeroPostVar bmKernel xs x =
      ((extPt xs n.succ - x) * (x - extPt xs n.castSucc)) / extStep xs n := by
  rw [gpZeroPostVar_eq_gpZeroPostCov]
  exact gpZeroPostCov_bmKernel_same_interval hpos hmono n hxL le_rfl hxR

/-! ### 4. Closed-form expressions for $\hat{\sigma}_{\mathrm{CV}}^2$,
$\hat{\sigma}_{\mathrm{ICV}}^2$, and $\hat{\sigma}_{\mathrm{ML}}^2$ -/

/-- Left boundary term $B_{1, N} = \frac{1}{N} \frac{(x_2 f_1 - x_1 f_2)^2}{x_1 x_2 \Delta x_1}$. -/
noncomputable def cvBoundaryLeft {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ) : ℝ :=
  if hN : 2 ≤ N then
    let x₁ := xs ⟨0, by omega⟩
    let x₂ := xs ⟨1, by omega⟩
    ((x₂ * f x₁ - x₁ * f x₂) ^ 2) / ((N : ℝ) * (x₁ * x₂ * (x₂ - x₁)))
  else 0

lemma cvBoundaryLeft_of_ge {N : ℕ} (hN : 2 ≤ N) (xs : Fin N → ℝ) (f : ℝ → ℝ) :
    cvBoundaryLeft xs f =
      ((xs ⟨1, by omega⟩ * f (xs ⟨0, by omega⟩) - xs ⟨0, by omega⟩ * f (xs ⟨1, by omega⟩)) ^ 2) /
        ((N : ℝ) * (xs ⟨0, by omega⟩ * xs ⟨1, by omega⟩ *
          (xs ⟨1, by omega⟩ - xs ⟨0, by omega⟩))) := by
  simp [cvBoundaryLeft, hN]

/-- Right boundary term $B_{2, N} = \frac{1}{N} \frac{(f_N - f_{N-1})^2}{\Delta x_{N-1}}$. -/
noncomputable def cvBoundaryRight {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ) : ℝ :=
  if hN : 2 ≤ N then
    let xPrev := xs ⟨N - 2, by omega⟩
    let xLast := xs ⟨N - 1, by omega⟩
    ((f xLast - f xPrev) ^ 2) / ((N : ℝ) * (xLast - xPrev))
  else 0

lemma cvBoundaryRight_of_ge {N : ℕ} (hN : 2 ≤ N) (xs : Fin N → ℝ) (f : ℝ → ℝ) :
    cvBoundaryRight xs f =
      ((f (xs ⟨N - 1, by omega⟩) - f (xs ⟨N - 2, by omega⟩)) ^ 2) /
        ((N : ℝ) * (xs ⟨N - 1, by omega⟩ - xs ⟨N - 2, by omega⟩)) := by
  simp [cvBoundaryRight, hN]

/-- Single interior cross-validation summand. -/
noncomputable def cvInteriorTerm {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ)
    (n : Fin N) (hn0 : 0 < n.1) (hn1 : n.1 + 1 < N) : ℝ :=
  let xPrev := xs ⟨n.1 - 1, by omega⟩
  let xCur := xs n
  let xNext := xs ⟨n.1 + 1, hn1⟩
  let dPrev := xCur - xPrev
  let dNext := xNext - xCur
  ((dPrev * (f xNext - f xCur) - dNext * (f xCur - f xPrev)) ^ 2) /
    ((dNext + dPrev) * dNext * dPrev)

lemma cvInteriorTerm_def {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ)
    (n : Fin N) (hn0 : 0 < n.1) (hn1 : n.1 + 1 < N) :
    cvInteriorTerm xs f n hn0 hn1 =
      (((xs n - xs ⟨n.1 - 1, by omega⟩) * (f (xs ⟨n.1 + 1, hn1⟩) - f (xs n)) -
        (xs ⟨n.1 + 1, hn1⟩ - xs n) * (f (xs n) - f (xs ⟨n.1 - 1, by omega⟩))) ^ 2) /
        (((xs ⟨n.1 + 1, hn1⟩ - xs n) + (xs n - xs ⟨n.1 - 1, by omega⟩)) *
          (xs ⟨n.1 + 1, hn1⟩ - xs n) * (xs n - xs ⟨n.1 - 1, by omega⟩)) := by rfl

/-- Interior cross-validation sum $I_N = \frac{1}{N} \sum_{n=2}^{N-1} \dots$. -/
noncomputable def cvInteriorSum {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ n : Fin N,
    if hn : 0 < n.1 ∧ n.1 + 1 < N then
      cvInteriorTerm xs f n hn.1 hn.2
    else 0) / (N : ℝ)

lemma cvInteriorSum_def {N : ℕ} (xs : Fin N → ℝ) (f : ℝ → ℝ) :
    cvInteriorSum xs f =
      (∑ n : Fin N,
        if hn : 0 < n.1 ∧ n.1 + 1 < N then
          cvInteriorTerm xs f n hn.1 hn.2
        else 0) / (N : ℝ) := by rfl

/-- Ordered retained nodes after removing observation `n` from `xs : Fin (M + 1) → ℝ`. -/
private def eraseNode {M : ℕ} (xs : Fin (M + 1) → ℝ) (n : Fin (M + 1)) : Fin M → ℝ :=
  fun k ↦ xs (n.succAbove k)

private lemma eraseNode_equiv_loo {M : ℕ} (xs : Fin (M + 1) → ℝ) (n : Fin (M + 1))
    (f : ℝ → ℝ) (x : ℝ) :
    looPostMean bmKernel xs f n x = gpZeroPostMean bmKernel (eraseNode xs n) f x ∧
      looPostVar bmKernel xs n x = gpZeroPostVar bmKernel (eraseNode xs n) x := by
  let e : Fin M ≃ {i : Fin (M + 1) // i ≠ n} :=
    { toFun := fun k ↦ ⟨n.succAbove k, Fin.succAbove_ne n k⟩
      invFun := fun i ↦
        if hi : i.1.1 < n.1 then
          ⟨i.1.1, hi.trans_le (Nat.le_of_lt_succ n.2)⟩
        else
          ⟨i.1.1 - 1, by
            have h1 := i.1.2
            have hne : i.1.1 ≠ n.1 := Fin.val_ne_of_ne i.2
            omega⟩
      left_inv := fun k ↦ by
        ext
        dsimp only
        by_cases hkn : k.castSucc < n
        · have hv : (n.succAbove k).1 = k.1 := by
            rw [Fin.succAbove_of_castSucc_lt _ _ hkn]; rfl
          have hlt : k.1 < n.1 := hkn
          simp [hv, hlt]
        · have hle : n ≤ k.castSucc := not_lt.mp hkn
          have hv : (n.succAbove k).1 = k.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
          have hnlt : ¬ (k.1 + 1 < n.1) := by have : n.1 ≤ k.1 := hle; omega
          simp [hv, hnlt]
      right_inv := fun i ↦ by
        ext
        dsimp only
        by_cases hi : i.1.1 < n.1
        · simp only [hi, ↓reduceDIte]
          have hlt : (⟨i.1.1, hi.trans_le (Nat.le_of_lt_succ n.2)⟩ : Fin M).castSucc < n :=
            Fin.mk_lt_mk.mpr hi
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
          rfl
        · simp only [hi, ↓reduceDIte]
          have h1 := i.1.2
          have hne : i.1.1 ≠ n.1 := Fin.val_ne_of_ne i.2
          have hgt : n.1 < i.1.1 := by omega
          have hm_lt : i.1.1 - 1 < M := by omega
          have hle : n ≤ (⟨i.1.1 - 1, hm_lt⟩ : Fin M).castSucc :=
            Fin.mk_le_mk.mpr (by dsimp; omega)
          rw [Fin.succAbove_of_le_castSucc _ _ hle]
          dsimp
          omega }
  rw [looPostMean_def, looPostVar_def]
  exact ⟨(gpZeroPostMean_comp_equiv e bmKernel (fun i : {i // i ≠ n} ↦ xs i.1) f x).symm,
    (gpZeroPostVar_comp_equiv e bmKernel (fun i : {i // i ≠ n} ↦ xs i.1) x).symm⟩

/-- Pointwise evaluation of each leave-one-out standardized squared residual
$[f(x_n) - m_{\setminus n}(x_n)]^2 / k_{\setminus n}(x_n)$ for `N ≥ 2`. -/
theorem looResidualTerm_bmKernel_eq {N : ℕ} (hN : 2 ≤ N) {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) (f : ℝ → ℝ) (n : Fin N) :
    (f (xs n) - looPostMean bmKernel xs f n (xs n)) ^ 2 /
        looPostVar bmKernel xs n (xs n) =
      if hn0 : n.1 = 0 then
        let x₁ := xs ⟨0, by omega⟩
        let x₂ := xs ⟨1, by omega⟩
        ((x₂ * f x₁ - x₁ * f x₂) ^ 2) / (x₁ * x₂ * (x₂ - x₁))
      else if hn1 : n.1 + 1 < N then
        cvInteriorTerm xs f n (Nat.pos_of_ne_zero hn0) hn1
      else
        let xPrev := xs ⟨N - 2, by omega⟩
        let xLast := xs ⟨N - 1, by omega⟩
        ((f xLast - f xPrev) ^ 2) / (xLast - xPrev) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  rcases eraseNode_equiv_loo xs n f (xs n) with ⟨hm_eq, hv_eq⟩
  rw [hm_eq, hv_eq]
  have hpos' : ∀ k : Fin M, 0 < eraseNode xs n k := fun k ↦ hpos (n.succAbove k)
  have hmono' : StrictMono (eraseNode xs n) :=
    fun a b hab ↦ hmono (Fin.succAbove_lt_succAbove_iff.mpr hab)
  split_ifs with hn0 hn1
  · -- Left boundary `n = 0`: `eraseNode xs 0 0 = xs 1`, and `0 < xs 0 < xs 1`
    have hn_eq : n = 0 := Fin.ext hn0
    subst hn_eq
    have her0 : eraseNode xs 0 ⟨0, hM⟩ = xs ⟨1, by omega⟩ := by simp [eraseNode]
    have hx0_le : 0 ≤ xs 0 := (hpos 0).le
    have hx0_lt : xs 0 < eraseNode xs 0 ⟨0, hM⟩ := by
      rw [her0]; exact hmono (Fin.mk_lt_mk.mpr zero_lt_one)
    have hxL0 : extPt (eraseNode xs 0) (⟨0, hM⟩ : Fin M).castSucc ≤ xs 0 := hx0_le
    have hxR0 : xs 0 ≤ extPt (eraseNode xs 0) (⟨0, hM⟩ : Fin M).succ := hx0_lt.le
    rw [gpZeroPostMean_bmKernel_first hM hpos' hmono' hx0_le hx0_lt.le f,
      gpZeroPostVar_bmKernel_interval hpos' hmono' ⟨0, hM⟩ hxL0 hxR0]
    have hc0 : extPt (eraseNode xs 0) (⟨0, hM⟩ : Fin M).castSucc = 0 := rfl
    have hs0 : extPt (eraseNode xs 0) (⟨0, hM⟩ : Fin M).succ = xs ⟨1, by omega⟩ := by
      rw [extPt_succ, her0]
    have hx0_eq : (⟨0, by omega⟩ : Fin (M + 1)) = 0 := rfl
    rw [extStep_apply, hc0, hs0, sub_zero, her0, hx0_eq]
    have hx1_pos : 0 < xs 0 := hpos 0
    have hx2_pos : 0 < xs ⟨1, by omega⟩ := hpos ⟨1, by omega⟩
    have hdiff_pos : 0 < xs ⟨1, by omega⟩ - xs 0 :=
      sub_pos.mpr (hmono (Fin.mk_lt_mk.mpr zero_lt_one))
    dsimp only
    field_simp [hx1_pos.ne', hx2_pos.ne', hdiff_pos.ne']
    ring
  · -- Interior index `0 < n.1` and `n.1 < M`: bracketed in `eraseNode xs n` by `k = n.1 - 1`
    -- and `k + 1 = n.1`!
    have hn_pos : 0 < n.1 := Nat.pos_of_ne_zero hn0
    have hnM : n.1 < M := Nat.lt_of_succ_lt_succ hn1
    let idxNext : Fin M := ⟨n.1, hnM⟩
    let idxPrev : Fin M := ⟨n.1 - 1, by omega⟩
    have her_prev : eraseNode xs n idxPrev = xs ⟨n.1 - 1, by omega⟩ := by
      dsimp [eraseNode, idxPrev]
      have hlt : (⟨n.1 - 1, by omega⟩ : Fin M).castSucc < n :=
        Fin.mk_lt_mk.mpr (by dsimp; omega)
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      rfl
    have her_next : eraseNode xs n idxNext = xs ⟨n.1 + 1, hn1⟩ := by
      dsimp [eraseNode, idxNext]
      have hle : n ≤ (⟨n.1, hnM⟩ : Fin M).castSucc := Fin.mk_le_mk.mpr le_rfl
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      rfl
    have hcast : extPt (eraseNode xs n) idxNext.castSucc = xs ⟨n.1 - 1, by omega⟩ := by
      have hc : idxNext.castSucc = idxPrev.succ := Fin.ext (by dsimp [idxNext, idxPrev]; omega)
      rw [hc, extPt_succ, her_prev]
    have hsucc : extPt (eraseNode xs n) idxNext.succ = xs ⟨n.1 + 1, hn1⟩ := by
      rw [extPt_succ, her_next]
    have hxL : extPt (eraseNode xs n) idxNext.castSucc ≤ xs n := by
      rw [hcast]; exact (hmono (Fin.mk_lt_mk.mpr (by omega))).le
    have hxR : xs n ≤ extPt (eraseNode xs n) idxNext.succ := by
      rw [hsucc]; exact (hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n.1))).le
    let g : ℝ → ℝ := fun x ↦ if x = 0 then 0 else f x
    have hg0 : g 0 = 0 := by simp [g]
    have hfg : f ∘ eraseNode xs n = g ∘ eraseNode xs n :=
      funext fun k ↦ by simp [g, (hpos' k).ne']
    have hg_obs : gpZeroPostMean bmKernel (eraseNode xs n) f (xs n) =
        gpZeroPostMean bmKernel (eraseNode xs n) g (xs n) := by
      rw [gpZeroPostMean_def, gpZeroPostMean_def, hfg]
    rw [hg_obs, gpZeroPostMean_bmKernel_interval hpos' hmono' idxNext hxL hxR hg0,
      gpZeroPostVar_bmKernel_interval hpos' hmono' idxNext hxL hxR]
    simp only [hcast, hsucc, extStep, g, (hpos ⟨n.1 - 1, by omega⟩).ne',
      (hpos ⟨n.1 + 1, hn1⟩).ne', ↓reduceIte, cvInteriorTerm]
    set xPrev := xs ⟨n.1 - 1, by omega⟩
    set xCur := xs n
    set xNext := xs ⟨n.1 + 1, hn1⟩
    have hd1 : 0 < xCur - xPrev := sub_pos.mpr (hmono (Fin.mk_lt_mk.mpr (by omega)))
    have hd2 : 0 < xNext - xCur := sub_pos.mpr (hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n.1)))
    have hsum_eq : xNext - xPrev = (xNext - xCur) + (xCur - xPrev) := by ring
    rw [hsum_eq]
    field_simp [hd1.ne', hd2.ne', (add_pos hd2 hd1).ne']
    ring
  · -- Right boundary `n.1 = M`: `eraseNode xs n ⟨M - 1, _⟩ = xs ⟨M - 1, _⟩ < xs ⟨M, _⟩`
    have hn_lt : n.1 < M + 1 := n.2
    have hn_eq : n = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by dsimp; omega)
    subst hn_eq
    have her_last : eraseNode xs ⟨M, Nat.lt_succ_self M⟩ ⟨M - 1, by omega⟩ =
        xs ⟨M - 1, by omega⟩ := by
      dsimp [eraseNode]
      have hlt : (⟨M - 1, by omega⟩ : Fin M).castSucc < ⟨M, Nat.lt_succ_self M⟩ :=
        Fin.mk_lt_mk.mpr (by dsimp; omega)
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      rfl
    have hx_gt : eraseNode xs ⟨M, Nat.lt_succ_self M⟩ ⟨M - 1, by omega⟩ <
        xs ⟨M, Nat.lt_succ_self M⟩ := by
      rw [her_last]; exact hmono (Fin.mk_lt_mk.mpr (by omega))
    rw [gpZeroPostMean_bmKernel_right hM hpos' hmono' hx_gt.le f,
      gpZeroPostVar_eq_gpZeroPostCov,
      gpZeroPostCov_bmKernel_right hM hpos' hmono' hx_gt.le le_rfl,
      her_last]
    rfl

/-- **Explicit Closed-Form Expression for $\hat{\sigma}_{\mathrm{CV}}^2$**:
for `N ≥ 2` and ordered positive points `0 < x_1 < \dots < x_N`,
`sigmaSqCV xs f = cvBoundaryLeft xs f + cvInteriorSum xs f + cvBoundaryRight xs f`. -/
theorem sigmaSqCV_eq_explicit {N : ℕ} (hN : 2 ≤ N) {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) (f : ℝ → ℝ) :
    sigmaSqCV xs f = cvBoundaryLeft xs f + cvInteriorSum xs f + cvBoundaryRight xs f := by
  rw [sigmaSqCV_def, sigmaSqCVGeneral_def, Fintype.card_fin]
  simp_rw [looResidualTerm_bmKernel_eq hN hpos hmono f]
  rw [cvBoundaryLeft, cvBoundaryRight, cvInteriorSum]
  simp only [hN, ↓reduceDIte]
  -- Split `∑ n : Fin N` into `n = 0`, `0 < n.1 ∧ n.1 + 1 < N`, and `n = N - 1`
  let i0 : Fin N := ⟨0, by omega⟩
  let iLast : Fin N := ⟨N - 1, by omega⟩
  have h0_ne_last : i0 ≠ iLast := fun h ↦ by
    have := Fin.ext_iff.mp h
    dsimp [i0, iLast] at this
    omega
  have hsum : (∑ n : Fin N,
      if hn0 : n.1 = 0 then
        ((xs ⟨1, by omega⟩ * f (xs ⟨0, by omega⟩) -
          xs ⟨0, by omega⟩ * f (xs ⟨1, by omega⟩)) ^ 2) /
          (xs ⟨0, by omega⟩ * xs ⟨1, by omega⟩ * (xs ⟨1, by omega⟩ - xs ⟨0, by omega⟩))
      else if hn1 : n.1 + 1 < N then
        cvInteriorTerm xs f n (Nat.pos_of_ne_zero hn0) hn1
      else
        ((f (xs ⟨N - 1, by omega⟩) - f (xs ⟨N - 2, by omega⟩)) ^ 2) /
          (xs ⟨N - 1, by omega⟩ - xs ⟨N - 2, by omega⟩)) =
      ((xs ⟨1, by omega⟩ * f (xs ⟨0, by omega⟩) -
        xs ⟨0, by omega⟩ * f (xs ⟨1, by omega⟩)) ^ 2) /
        (xs ⟨0, by omega⟩ * xs ⟨1, by omega⟩ * (xs ⟨1, by omega⟩ - xs ⟨0, by omega⟩)) +
      (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
        cvInteriorTerm xs f n hn.1 hn.2 else 0) +
      ((f (xs ⟨N - 1, by omega⟩) - f (xs ⟨N - 2, by omega⟩)) ^ 2) /
        (xs ⟨N - 1, by omega⟩ - xs ⟨N - 2, by omega⟩) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hlast_mem : iLast ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ iLast⟩
    rw [← Finset.add_sum_erase _ _ hlast_mem]
    have ht0 : (if hn0 : i0.1 = 0 then
        ((xs ⟨1, by omega⟩ * f (xs ⟨0, by omega⟩) -
          xs ⟨0, by omega⟩ * f (xs ⟨1, by omega⟩)) ^ 2) /
          (xs ⟨0, by omega⟩ * xs ⟨1, by omega⟩ * (xs ⟨1, by omega⟩ - xs ⟨0, by omega⟩))
      else if hn1 : i0.1 + 1 < N then
        cvInteriorTerm xs f i0 (Nat.pos_of_ne_zero hn0) hn1
      else
        ((f (xs ⟨N - 1, by omega⟩) - f (xs ⟨N - 2, by omega⟩)) ^ 2) /
          (xs ⟨N - 1, by omega⟩ - xs ⟨N - 2, by omega⟩)) =
      ((xs ⟨1, by omega⟩ * f (xs ⟨0, by omega⟩) -
        xs ⟨0, by omega⟩ * f (xs ⟨1, by omega⟩)) ^ 2) /
        (xs ⟨0, by omega⟩ * xs ⟨1, by omega⟩ * (xs ⟨1, by omega⟩ - xs ⟨0, by omega⟩)) := by
      simp [i0]
    have htLast : (if hn0 : iLast.1 = 0 then
        ((xs ⟨1, by omega⟩ * f (xs ⟨0, by omega⟩) -
          xs ⟨0, by omega⟩ * f (xs ⟨1, by omega⟩)) ^ 2) /
          (xs ⟨0, by omega⟩ * xs ⟨1, by omega⟩ * (xs ⟨1, by omega⟩ - xs ⟨0, by omega⟩))
      else if hn1 : iLast.1 + 1 < N then
        cvInteriorTerm xs f iLast (Nat.pos_of_ne_zero hn0) hn1
      else
        ((f (xs ⟨N - 1, by omega⟩) - f (xs ⟨N - 2, by omega⟩)) ^ 2) /
          (xs ⟨N - 1, by omega⟩ - xs ⟨N - 2, by omega⟩)) =
      ((f (xs ⟨N - 1, by omega⟩) - f (xs ⟨N - 2, by omega⟩)) ^ 2) /
        (xs ⟨N - 1, by omega⟩ - xs ⟨N - 2, by omega⟩) := by
      have hne0 : iLast.1 ≠ 0 := by dsimp [iLast]; omega
      have hnlt : ¬ (iLast.1 + 1 < N) := by dsimp [iLast]; omega
      simp [hne0, hnlt]
    have hrest : ∑ n ∈ (Finset.univ.erase i0).erase iLast,
        (if hn0 : n.1 = 0 then
          ((xs ⟨1, by omega⟩ * f (xs ⟨0, by omega⟩) -
            xs ⟨0, by omega⟩ * f (xs ⟨1, by omega⟩)) ^ 2) /
            (xs ⟨0, by omega⟩ * xs ⟨1, by omega⟩ * (xs ⟨1, by omega⟩ - xs ⟨0, by omega⟩))
        else if hn1 : n.1 + 1 < N then
          cvInteriorTerm xs f n (Nat.pos_of_ne_zero hn0) hn1
        else
          ((f (xs ⟨N - 1, by omega⟩) - f (xs ⟨N - 2, by omega⟩)) ^ 2) /
            (xs ⟨N - 1, by omega⟩ - xs ⟨N - 2, by omega⟩)) =
        ∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
          cvInteriorTerm xs f n hn.1 hn.2 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_ne_last : n ≠ iLast := (Finset.mem_erase.mp hn).1
        have hn_ne_0 : n ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        have hn0 : n.1 ≠ 0 := fun h ↦ hn_ne_0 (Fin.ext h)
        have hn1 : n.1 + 1 < N := by
          have := n.2
          have : n.1 ≠ N - 1 := fun h ↦ hn_ne_last (Fin.ext h)
          omega
        have hn_pos : 0 < n.1 := Nat.pos_of_ne_zero hn0
        simp [hn0, hn1, hn_pos]
      · intro n _ hnot
        by_cases h0 : n = i0
        · subst h0; simp [i0]
        · have hlast : n = iLast := by
            by_contra hnl
            exact hnot (Finset.mem_erase.mpr ⟨hnl, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ n⟩⟩)
          subst hlast
          have hnlt : ¬ (iLast.1 + 1 < N) := by dsimp [iLast]; omega
          simp [hnlt]
    rw [ht0, htLast, hrest]
    ring
  rw [hsum, add_div, add_div, div_div, div_div]
  ring

/-- **Explicit Closed-Form Expression for $\hat{\sigma}_{\mathrm{ICV}}^2$**:
for `N ≥ 2` and ordered positive points `0 < x_1 < \dots < x_N`,
`sigmaSqICV xs f = cvInteriorSum xs f`. -/
theorem sigmaSqICV_eq_cvInteriorSum {N : ℕ} {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) (f : ℝ → ℝ) :
    sigmaSqICV xs f = cvInteriorSum xs f := by
  by_cases hN : 2 ≤ N
  · rw [sigmaSqICV_def, sigmaSqICVGeneral_def, cvInteriorSum]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hn
    · rw [looResidualTerm_bmKernel_eq hN hpos hmono f n]
      have hn0 : n.1 ≠ 0 := Nat.ne_of_gt hn.1
      simp [hn0, hn.2]
    · rfl
  · rw [sigmaSqICV_def, sigmaSqICVGeneral_def, cvInteriorSum]
    have hfilt : Finset.univ.filter (fun n : Fin N ↦ 0 < n.1 ∧ n.1 + 1 < N) = ∅ := by
      ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hn0 hn1; have := n.2; omega
    have hsum0 : (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
        cvInteriorTerm xs f n hn.1 hn.2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hnot : ¬ (0 < n.1 ∧ n.1 + 1 < N) := by rintro ⟨_, _⟩; omega
      simp [hnot]
    rw [hfilt, Finset.sum_empty, hsum0]

/-- **Explicit Closed-Form Expression for $\hat{\sigma}_{\mathrm{ML}}^2$**:
for ordered positive points
`0 < x_1 < \dots < x_N` and `f 0 = 0`,
$\hat{\sigma}_{\mathrm{ML}}^2 = \frac{1}{N} \sum_{n=0}^{N-1}
[f(x_{n+1}) - f(x_n)]^2 / \Delta x_n$. -/
theorem sigmaSqML_eq_explicit {N : ℕ} {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    sigmaSqML xs f =
      (∑ n : Fin N, (f (extPt xs n.succ) - f (extPt xs n.castSucc)) ^ 2 / extStep xs n) /
        (N : ℝ) := by
  have hPD := posDef_gramMatrix_bmKernel hpos hmono
  rw [sigmaSqML_def, sigmaSqMLGeneral_eq_sigmaSqMLSequential hPD f, sigmaSqMLSequential_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn0 : n.1 = 0
  · have hempty : IsEmpty {i : Fin N // i < n} :=
      ⟨fun i ↦ Nat.not_lt_zero i.1.1 (hn0 ▸ Fin.mk_lt_mk.mp i.2)⟩
    have hm0 : gpZeroPostMean bmKernel (fun i : {i : Fin N // i < n} ↦ xs i.1) f (xs n) = 0 := by
      rw [gpZeroPostMean_def]; simp [dotProduct]
    have hv0 : gpZeroPostVar bmKernel (fun i : {i : Fin N // i < n} ↦ xs i.1) (xs n) = xs n := by
      rw [gpZeroPostVar_def]; simp [dotProduct]
    have hc0 : extPt xs n.castSucc = 0 := by
      have h0 : n.castSucc = 0 := Fin.ext hn0
      rw [h0, extPt_zero]
    rw [hm0, hv0]
    simp [extStep, hc0, hf0]
  · have hn_pos : 0 < n.1 := Nat.pos_of_ne_zero hn0
    let pref : Fin n.1 → ℝ := fun k ↦ xs ⟨k.1, k.2.trans n.2⟩
    let e : Fin n.1 ≃ {i : Fin N // i < n} :=
      { toFun := fun k ↦ ⟨⟨k.1, k.2.trans n.2⟩, Fin.mk_lt_mk.mpr k.2⟩
        invFun := fun i ↦ ⟨i.1.1, Fin.mk_lt_mk.mp i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hm_eq := gpZeroPostMean_comp_equiv e bmKernel
      (fun i : {i : Fin N // i < n} ↦ xs i.1) f (xs n)
    have hv_eq := gpZeroPostVar_comp_equiv e bmKernel
      (fun i : {i : Fin N // i < n} ↦ xs i.1) (xs n)
    rw [← hm_eq, ← hv_eq]
    have hpos_p : ∀ k : Fin n.1, 0 < pref k := fun k ↦ hpos _
    have hmono_p : StrictMono pref :=
      fun a b hab ↦ hmono (Fin.mk_lt_mk.mpr hab)
    have hx_gt : pref ⟨n.1 - 1, by omega⟩ < xs n :=
      hmono (Fin.mk_lt_mk.mpr (by omega))
    change (f (xs n) - gpZeroPostMean bmKernel pref f (xs n)) ^ 2 /
        gpZeroPostVar bmKernel pref (xs n) =
      (f (extPt xs n.succ) - f (extPt xs n.castSucc)) ^ 2 / extStep xs n
    rw [gpZeroPostMean_bmKernel_right hn_pos hpos_p hmono_p hx_gt.le f,
      gpZeroPostVar_eq_gpZeroPostCov,
      gpZeroPostCov_bmKernel_right hn_pos hpos_p hmono_p hx_gt.le le_rfl]
    have hc : extPt xs n.castSucc = xs ⟨n.1 - 1, by omega⟩ := by
      have hsucc : n.castSucc = (⟨n.1 - 1, by omega⟩ : Fin N).succ := Fin.ext (by dsimp; omega)
      rw [hsucc, extPt_succ]
    simp [pref, extStep, hc]

end ExtendedNodes

end Papers.arxiv_2307_07466
