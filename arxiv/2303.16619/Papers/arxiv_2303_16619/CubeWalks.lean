module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Elyassaf Loyfer, "An
   Elementary Proof of the First LP Bound on the Rate of Binary Codes", arXiv:2303.16619 (v1),
   https://arxiv.org/abs/2303.16619. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16619.FourierDelsarte

/-!
# Section 4 (Part I): Level Indicators, Cube Adjacency Operator, and Walk Counting

This module formalizes the first part of Section 4 (*The Proof*) and Equation (12) of Section 5 of
Linial and Loyfer, *An Elementary Proof of the First LP Bound on the Rate of Binary Codes*
(`arXiv:2303.16619v1`):

1. **Level indicators and Krawtchouk transforms**: the $j$-th level indicator
   $L_j(x) := \mathbbm{1}_{[|x| = j]}$ (Equation (8)), the
   Krawtchouk Fourier identity $2^n \widehat{L_j}(x) = K_j(|x|)$ (Equation (12)), support
   cardinality $|\mathrm{supp}(L_j)| = \binom{n}{j}$, and the
   first-level Fourier transform $2^n \langle L_1, \chi_x \rangle = n - 2|x|$ (display lines
   303–307) with $\widehat{x \mapsto n - 2|x|} = L_1$.
2. **Test functions $\phi_m$ and $\Gamma_r$**: the potential
   $\phi_m(x) := (n - 2|x|)^m - (n - 2d)^m$ (Equation (6)) and the
   spectral test function $\widehat{\Gamma}_r := L_r + L_{r-1}$ (Equation (7)), together with
   sign, support, and nonnegativity properties.
3. **Hamming cube adjacency operator $A$**: the adjacency kernel
   $A(x, y) := \mathbbm{1}_{[|x + y| = 1]}$, the operator
   $(A h)(x) = (L_1 *_{\mathrm{Fourier}} h)(x)$ (display lines 314–317), the polynomial operator
   identity $\widehat{\phi_m} *_{\mathrm{Fourier}} \widehat{\Gamma}_r =
   (A^m - (n - 2d)^m I)\widehat{\Gamma}_r$ (line 320), and the main feasibility reduction
   $A^m(L_r + L_{r-1}) \ge ((n - 2d)^m + 1)(L_r + L_{r-1})$ (Equation (9)).
4. **Walk counts $P_{r, m, j}$ and combinatorial sandwich**: explicit bijection between $A^m L_s(x)$
   and length-$m$ walks on the Hamming cube ending in level $s$ (`cubeWalksToLevel`), the radial
   birth–death step identity $(A(F \circ |\cdot|))(x) = (n - |x|)F(|x| + 1) + |x|F(|x| - 1)$
   (lines 360–361), bipartiteness/parity vanishing (lines 333–334), the level-to-level walk count
   $P_{r, m, j}$, the lower bound
   $A^m(L_r + L_{r-1})(x) \ge P_{r, m, -1} L_r(x) + P_{r-1, m, 1} L_{r-1}(x)$ (Equation (10)),
   and the exact non-asymptotic two-sided walk-count sandwich
   $$\binom{m}{(m - j)/2} (n - r - m)^{(m + j)/2} (r - m)^{(m - j)/2} \le P_{r, m, j} \le
     \binom{m}{(m - j)/2} (n - r + m)^{(m + j)/2} (r + m)^{(m - j)/2}$$
   underlying Proposition 2.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2303_16619

open Finset

/-! ### 1. Level Indicators $L_j$, Krawtchouk Transform, and First-Level Fourier Identity -/

/-- Indicator function $L_j(x) := \mathbbm{1}_{[|x| = j]}$ of the $j$-th level of the Hamming
cube $\mathbb{F}_2^n$ (Section 4, Equation (8), line 272). -/
def levelIndicator (n j : ℕ) (x : BinaryCube n) : ℝ :=
  if hammingNorm x = j then 1 else 0

theorem levelIndicator_def (n j : ℕ) (x : BinaryCube n) :
    levelIndicator n j x = if hammingNorm x = j then 1 else 0 := rfl

theorem levelIndicator_nonneg (n j : ℕ) (x : BinaryCube n) : 0 ≤ levelIndicator n j x := by
  by_cases h : hammingNorm x = j <;> simp [levelIndicator_def, h]

/-- **Section 5, Equation (12) (`\label{eq:krawtchouk}`, lines 440–446)**:
The character sum over the $j$-th level of the binary cube equals the binary Krawtchouk polynomial
$K_j(|x|) = \mathrm{TauCeti.krawtchouk}\,2\,n\,j\,|x| =
\sum_{i=0}^{j} (-1)^i \binom{|x|}{i} \binom{n - |x|}{j - i}$ (note that the source display on
line 441 has a typographical slip in the binomial indices), and hence
$2^n \widehat{L_j}(x) = K_j(|x|)$. -/
theorem two_pow_mul_fourierTransform_levelIndicator {n : ℕ} (j : ℕ) (x : BinaryCube n) :
    (2 : ℝ) ^ n * fourierTransform (levelIndicator n j) x =
      (TauCeti.krawtchouk 2 n j (hammingNorm x) : ℝ) := by
  rw [fourierTransform_def, mul_inv_cancel_left₀ (by positivity)]
  simp only [levelIndicator_def, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hprim : IsPrimitiveRoot (-1 : ℂ) 2 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl ↦ ?_⟩
    rcases Nat.even_or_odd l with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m, by ring⟩
    · exfalso; rw [pow_add, pow_one, pow_mul] at hl; norm_num at hl
  have hC := TauCeti.sum_hammingNorm_eq_zmod_pow_dotProduct (ι := Fin n) hprim x j
  simp only [Fintype.card_fin] at hC
  have hcast : ((∑ v ∈ Finset.univ.filter (fun v : BinaryCube n ↦ hammingNorm v = j),
      fourierChar x v : ℝ) : ℂ) =
      (TauCeti.krawtchouk 2 n j (hammingNorm x) : ℂ) := by
    simpa [fourierChar_def] using hC
  exact_mod_cast hcast

private lemma krawtchouk_two_at_zero (n j : ℕ) :
    TauCeti.krawtchouk 2 n j 0 = (n.choose j : ℤ) := by
  rw [TauCeti.krawtchouk_def, Finset.sum_eq_single 0]
  · simp
  · intro a _ ha0; rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ha0)]; simp
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) h0

/-- The support of $L_j$ is the $j$-th level $\{x \in \mathbb{F}_2^n : |x| = j\}$. -/
theorem supportFinset_levelIndicator (n j : ℕ) :
    supportFinset (levelIndicator n j) =
      Finset.univ.filter (fun x : BinaryCube n ↦ hammingNorm x = j) := by
  ext x; simp [levelIndicator_def]

/-- The $j$-th level of $\mathbb{F}_2^n$ has cardinality $\binom{n}{j}$. -/
theorem card_supportFinset_levelIndicator (n j : ℕ) :
    (supportFinset (levelIndicator n j)).card = n.choose j := by
  have h0 := two_pow_mul_fourierTransform_levelIndicator (n := n) j 0
  rw [two_pow_mul_fourierTransform_zero, hammingNorm_zero, krawtchouk_two_at_zero] at h0
  have hsum : ∑ y : BinaryCube n, levelIndicator n j y =
      ((supportFinset (levelIndicator n j)).card : ℝ) := by
    simp [supportFinset_levelIndicator, levelIndicator_def]
  rw [hsum] at h0
  exact_mod_cast h0

private lemma krawtchouk_two_one_eq (n k : ℕ) (hk : k ≤ n) :
    TauCeti.krawtchouk 2 n 1 k = (n : ℤ) - 2 * (k : ℤ) := by
  rw [TauCeti.krawtchouk_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.cast_sub hk]
  ring

private lemma fourierTransform_smul {n : ℕ} (c : ℝ) (f : BinaryCube n → ℝ) (x : BinaryCube n) :
    fourierTransform (fun y ↦ c * f y) x = c * fourierTransform f x := by
  simp only [fourierTransform_def]
  rw [← mul_left_comm ((2 : ℝ) ^ n)⁻¹ c]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Section 4, display lines 303–307**:
$2^n \langle L_1, \chi_x \rangle = \sum_{y \in \mathbb{F}_2^n : |y| = 1} \chi_x(y) = n - 2|x|$. -/
theorem two_pow_mul_fourierTransform_levelIndicator_one {n : ℕ} (x : BinaryCube n) :
    (2 : ℝ) ^ n * fourierTransform (levelIndicator n 1) x =
      (n : ℝ) - 2 * (hammingNorm x : ℝ) := by
  rw [two_pow_mul_fourierTransform_levelIndicator]
  have hle : hammingNorm x ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  rw [krawtchouk_two_one_eq n (hammingNorm x) hle]
  push_cast; rfl

/-- The Fourier transform of the linear weight function $x \mapsto n - 2|x|$ is the first-level
indicator $L_1$ (Section 4, lines 300–301). -/
theorem fourierTransform_linearWeight (n : ℕ) :
    fourierTransform (fun x : BinaryCube n ↦ (n : ℝ) - 2 * (hammingNorm x : ℝ)) =
      levelIndicator n 1 := by
  ext x
  have h1 : (fun y : BinaryCube n ↦ (n : ℝ) - 2 * (hammingNorm y : ℝ)) =
      fun y ↦ (2 : ℝ) ^ n * fourierTransform (levelIndicator n 1) y :=
    funext fun y ↦ (two_pow_mul_fourierTransform_levelIndicator_one y).symm
  rw [h1, fourierTransform_smul, fourierTransform_fourierTransform,
    mul_inv_cancel_left₀ (by positivity)]

/-! ### 2. Potential $\phi_m$ and Spectral Test Function $\widehat{\Gamma}_r = L_r + L_{r-1}$ -/

/-- The potential function $\phi_m(x) := (n - 2|x|)^m - (n - 2d)^m$ (Section 4, Equation (6),
line 263). -/
def ourPhi (n d m : ℕ) (x : BinaryCube n) : ℝ :=
  ((n : ℝ) - 2 * (hammingNorm x : ℝ)) ^ m - ((n : ℝ) - 2 * (d : ℝ)) ^ m

theorem ourPhi_def (n d m : ℕ) (x : BinaryCube n) :
    ourPhi n d m x = ((n : ℝ) - 2 * (hammingNorm x : ℝ)) ^ m - ((n : ℝ) - 2 * (d : ℝ)) ^ m := rfl

/-- When $m$ is odd, $\phi_m(x) \le 0$ whenever $|x| \ge d$ (Section 4, line 291). -/
theorem ourPhi_nonpos_of_le {n d m : ℕ} (hm : Odd m) {x : BinaryCube n}
    (hx : d ≤ hammingNorm x) :
    ourPhi n d m x ≤ 0 := by
  rw [ourPhi_def, sub_nonpos]
  have hle : (n : ℝ) - 2 * (hammingNorm x : ℝ) ≤ (n : ℝ) - 2 * (d : ℝ) := by
    have : (d : ℝ) ≤ (hammingNorm x : ℝ) := by exact_mod_cast hx
    linarith
  exact hm.strictMono_pow.monotone hle

/-- When $m$ is odd and $d \ge 1$, $\phi_m(0) = n^m - (n - 2d)^m > 0$ (Section 4, line 292). -/
theorem ourPhi_zero_pos {n d m : ℕ} (hm : Odd m) (hd : 1 ≤ d) :
    0 < ourPhi n d m 0 := by
  rw [ourPhi_def, hammingNorm_zero, Nat.cast_zero, mul_zero, sub_zero, sub_pos]
  have hlt : (n : ℝ) - 2 * (d : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  exact hm.strictMono_pow hlt

/-- When $2d \le n$, $\phi_m(0) = n^m - (n - 2d)^m \le n^m$ (Section 4, line 410). -/
theorem ourPhi_zero_le_pow {n d m : ℕ} (hd : 2 * d ≤ n) :
    ourPhi n d m 0 ≤ (n : ℝ) ^ m := by
  rw [ourPhi_def, hammingNorm_zero, Nat.cast_zero, mul_zero, sub_zero, sub_le_self_iff]
  have hnn : (0 : ℝ) ≤ (n : ℝ) - 2 * (d : ℝ) := by
    have : 2 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd
    linarith
  positivity

/-- The spectral test function $\widehat{\Gamma}_r := L_r + L_{r-1}$ (Section 4, Equation (7),
line 266). -/
def ourGammaHat (n r : ℕ) (x : BinaryCube n) : ℝ :=
  levelIndicator n r x + levelIndicator n (r - 1) x

theorem ourGammaHat_def (n r : ℕ) (x : BinaryCube n) :
    ourGammaHat n r x = levelIndicator n r x + levelIndicator n (r - 1) x := rfl

theorem ourGammaHat_nonneg (n r : ℕ) (x : BinaryCube n) : 0 ≤ ourGammaHat n r x :=
  add_nonneg (levelIndicator_nonneg n r x) (levelIndicator_nonneg n (r - 1) x)

/-- The physical-space function $\Gamma_r : \mathbb{F}_2^n \to \mathbb{R}$ whose Fourier transform
is $\widehat{\Gamma}_r = L_r + L_{r-1}$. -/
def ourGamma (n r : ℕ) (x : BinaryCube n) : ℝ :=
  (2 : ℝ) ^ n * fourierTransform (ourGammaHat n r) x

@[simp]
theorem fourierTransform_ourGamma (n r : ℕ) :
    fourierTransform (ourGamma n r) = ourGammaHat n r := by
  ext x
  change fourierTransform (fun y ↦ (2 : ℝ) ^ n * fourierTransform (ourGammaHat n r) y) x = _
  rw [fourierTransform_smul, fourierTransform_fourierTransform,
    mul_inv_cancel_left₀ (by positivity)]

/-- When $r \le n$, $\Gamma_r$ is nonzero. -/
theorem ourGamma_ne_zero {n r : ℕ} (hr : r ≤ n) : ourGamma n r ≠ 0 := by
  intro h0
  have hhat : ourGammaHat n r = 0 := by
    rw [← fourierTransform_ourGamma, h0]
    ext x; simp [fourierTransform_def]
  have hpos : 0 < (supportFinset (levelIndicator n r)).card := by
    rw [card_supportFinset_levelIndicator]; exact Nat.choose_pos hr
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  rw [supportFinset_levelIndicator, Finset.mem_filter] at hx
  have hval : ourGammaHat n r x = 0 := congrFun hhat x
  have hge : 1 ≤ ourGammaHat n r x := by
    have hLr : levelIndicator n r x = 1 := by simp [levelIndicator_def, hx.2]
    rw [ourGammaHat_def, hLr]
    linarith [levelIndicator_nonneg n (r - 1) x]
  linarith

/-- For $1 \le r$, the support of $\widehat{\Gamma}_r = L_r + L_{r-1}$ has cardinality
$\binom{n}{r} + \binom{n}{r - 1}$. -/
theorem card_supportFinset_ourGammaHat {n r : ℕ} (hr : 1 ≤ r) :
    (supportFinset (ourGammaHat n r)).card = n.choose r + n.choose (r - 1) := by
  have hunion :
      supportFinset (ourGammaHat n r) =
        supportFinset (levelIndicator n r) ∪ supportFinset (levelIndicator n (r - 1)) := by
    ext x
    simp only [mem_supportFinset, Finset.mem_union, ourGammaHat_def]
    have h1 := levelIndicator_nonneg n r x
    have h2 := levelIndicator_nonneg n (r - 1) x
    constructor
    · intro hne
      by_contra h
      push Not at h
      exact hne (by linarith [h.1, h.2])
    · rintro (h | h)
      · exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne h1 (Ne.symm h)) h2).ne'
      · exact (add_pos_of_nonneg_of_pos h1 (lt_of_le_of_ne h2 (Ne.symm h))).ne'
  have hdisj :
      Disjoint (supportFinset (levelIndicator n r))
        (supportFinset (levelIndicator n (r - 1))) := by
    rw [Finset.disjoint_left]
    intro x hxr hxr1
    rw [supportFinset_levelIndicator, Finset.mem_filter] at hxr hxr1
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_supportFinset_levelIndicator, card_supportFinset_levelIndicator]

/-- When $1 \le r$ and $2r \le n + 1$ (i.e. $r \le (n + 1)/2$),
$|\mathrm{supp}(\widehat{\Gamma}_r)| \le 2 \binom{n}{r}$ (Section 4, line 410). -/
theorem card_supportFinset_ourGammaHat_le {n r : ℕ} (hr : 1 ≤ r) (hrn : 2 * r ≤ n + 1) :
    (supportFinset (ourGammaHat n r)).card ≤ 2 * n.choose r := by
  rw [card_supportFinset_ourGammaHat hr, two_mul]
  refine Nat.add_le_add_left ?_ _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_sub_cancel_left, add_comm 1 k]
  have hrec := Nat.choose_succ_right_eq n k
  have hle : n.choose k * (k + 1) ≤ n.choose k * (n - k) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [← hrec] at hle
  exact Nat.le_of_mul_le_mul_right hle (by omega)

/-! ### 3. Hamming Cube Adjacency Matrix $A$ and Operator Reduction (Equation (9)) -/

/-- Adjacency matrix $A(x, y) := \mathbbm{1}_{[|x + y| = 1]}$ of the Hamming cube $\mathbb{F}_2^n$
(Section 4, line 310). -/
def cubeAdjMatrix (n : ℕ) (x y : BinaryCube n) : ℝ :=
  if hammingNorm (x + y) = 1 then 1 else 0

/-- Adjacency operator $(A h)(x) := \sum_{y \in \mathbb{F}_2^n} A(x, y) h(y)$ on functions on
$\mathbb{F}_2^n$ (Section 4, display lines 316–317). -/
def cubeAdjOp (n : ℕ) (h : BinaryCube n → ℝ) (x : BinaryCube n) : ℝ :=
  ∑ y : BinaryCube n, cubeAdjMatrix n x y * h y

theorem cubeAdjOp_def (n : ℕ) (h : BinaryCube n → ℝ) (x : BinaryCube n) :
    cubeAdjOp n h x = ∑ y : BinaryCube n, cubeAdjMatrix n x y * h y := rfl

/-- **Section 4, display lines 314–317**:
Fourier convolution with $L_1$ is equivalent to applying the adjacency operator $A$:
$(L_1 *_{\mathrm{Fourier}} h)(x) = (A h)(x)$. -/
theorem fourierConv_levelIndicator_one (n : ℕ) (h : BinaryCube n → ℝ) (x : BinaryCube n) :
    fourierConv (levelIndicator n 1) h x = cubeAdjOp n h x := by
  rw [fourierConv_def, cubeAdjOp_def]
  calc ∑ y : BinaryCube n, levelIndicator n 1 y * h (x + y)
      = ∑ z : BinaryCube n, levelIndicator n 1 (z + x) * h (x + (z + x)) :=
        (Equiv.sum_comp (Equiv.addRight x) (fun y ↦ levelIndicator n 1 y * h (x + y))).symm
    _ = ∑ z : BinaryCube n, cubeAdjMatrix n x z * h z :=
        Finset.sum_congr rfl fun z _ ↦ by
          have hxz : x + (z + x) = z := by
            calc x + (z + x) = z + (x + x) := by abel
              _ = z := by simp [binaryCube_add_self]
          rw [hxz, add_comm z x]; rfl

private lemma fourierTransform_one_eq_ite (n : ℕ) (x : BinaryCube n) :
    fourierTransform (fun _ : BinaryCube n ↦ (1 : ℝ)) x = if x = 0 then 1 else 0 := by
  rw [show (fun _ : BinaryCube n ↦ (1 : ℝ)) = fourierChar 0 by ext y; simp]
  exact cubeInner_fourierChar x 0

/-- For every $m \in \mathbb{N}$ and $h : \mathbb{F}_2^n \to \mathbb{R}$,
$\widehat{(n - 2|\cdot|)^m} *_{\mathrm{Fourier}} h = A^m h$. -/
theorem fourierConv_fourierTransform_linearWeight_pow (n m : ℕ) (h : BinaryCube n → ℝ) :
    fourierConv
      (fourierTransform (fun x : BinaryCube n ↦ ((n : ℝ) - 2 * (hammingNorm x : ℝ)) ^ m)) h =
      (cubeAdjOp n)^[m] h := by
  induction m generalizing h with
  | zero =>
    ext x
    simp [fourierConv_def, fourierTransform_one_eq_ite]
  | succ m ih =>
    ext x
    have hpow : (fun y : BinaryCube n ↦ ((n : ℝ) - 2 * (hammingNorm y : ℝ)) ^ (m + 1)) =
        fun y ↦ ((n : ℝ) - 2 * (hammingNorm y : ℝ)) *
          ((n : ℝ) - 2 * (hammingNorm y : ℝ)) ^ m := by
      ext y; rw [pow_succ']
    rw [hpow, show fourierTransform (fun y : BinaryCube n ↦
        ((n : ℝ) - 2 * (hammingNorm y : ℝ)) * ((n : ℝ) - 2 * (hammingNorm y : ℝ)) ^ m) =
      fourierConv
        (fourierTransform (fun y : BinaryCube n ↦ (n : ℝ) - 2 * (hammingNorm y : ℝ)))
        (fourierTransform (fun y : BinaryCube n ↦ ((n : ℝ) - 2 * (hammingNorm y : ℝ)) ^ m)) from
      funext (fourierTransform_mul _ _),
      fourierTransform_linearWeight, fourierConv_assoc, ih,
      fourierConv_levelIndicator_one, Function.iterate_succ_apply']

/-- **Section 4, line 320**:
$(\widehat{\phi_m} *_{\mathrm{Fourier}} h)(x) = (A^m h)(x) - (n - 2d)^m h(x)$. -/
theorem fourierConv_fourierTransform_ourPhi (n d m : ℕ) (h : BinaryCube n → ℝ)
    (x : BinaryCube n) :
    fourierConv (fourierTransform (ourPhi n d m)) h x =
      (cubeAdjOp n)^[m] h x - ((n : ℝ) - 2 * (d : ℝ)) ^ m * h x := by
  have hsub : fourierTransform (ourPhi n d m) =
      fun y ↦ fourierTransform
          (fun z : BinaryCube n ↦ ((n : ℝ) - 2 * (hammingNorm z : ℝ)) ^ m) y -
        ((n : ℝ) - 2 * (d : ℝ)) ^ m *
          fourierTransform (fun _ : BinaryCube n ↦ (1 : ℝ)) y := by
    ext y
    have h1 : fourierTransform
        (fun _ : BinaryCube n ↦ ((n : ℝ) - 2 * (d : ℝ)) ^ m * (1 : ℝ)) y =
      ((n : ℝ) - 2 * (d : ℝ)) ^ m *
        fourierTransform (fun _ : BinaryCube n ↦ (1 : ℝ)) y :=
      fourierTransform_smul _ _ y
    rw [← h1]
    simp only [fourierTransform_def, ourPhi_def, mul_one, mul_sub,
      Finset.sum_sub_distrib]
  have hconv_sub :
      fourierConv (fourierTransform (ourPhi n d m)) h x =
        fourierConv (fourierTransform
          (fun z : BinaryCube n ↦ ((n : ℝ) - 2 * (hammingNorm z : ℝ)) ^ m)) h x -
        ((n : ℝ) - 2 * (d : ℝ)) ^ m *
          fourierConv (fourierTransform (fun _ : BinaryCube n ↦ (1 : ℝ))) h x := by
    simp only [fourierConv_def, hsub, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum]
  rw [hconv_sub, fourierConv_fourierTransform_linearWeight_pow]
  congr 2
  simp [fourierConv_def, fourierTransform_one_eq_ite]

/-- **Main Goal Reduction (Section 4, Equation (9), line 323)**:
$\widehat{\phi_m} *_{\mathrm{Fourier}} \widehat{\Gamma}_r \ge \widehat{\Gamma}_r$ holds if and only
if $A^m (L_r + L_{r-1})(x) \ge ((n - 2d)^m + 1) (L_r + L_{r-1})(x)$ for all
$x \in \mathbb{F}_2^n$. -/
theorem main_goal_iff (n d m r : ℕ) :
    (∀ x : BinaryCube n,
      ourGammaHat n r x ≤ fourierConv (fourierTransform (ourPhi n d m)) (ourGammaHat n r) x) ↔
    (∀ x : BinaryCube n,
      (((n : ℝ) - 2 * (d : ℝ)) ^ m + 1) * ourGammaHat n r x ≤
        (cubeAdjOp n)^[m] (ourGammaHat n r) x) := by
  refine forall_congr' fun x ↦ ?_
  rw [fourierConv_fourierTransform_ourPhi]
  constructor <;> intro h <;> linarith

/-! ### 4. Coordinate-Flip Decomposition, Radial Step Formula, and Walk Counts $P_{r, m, j}$ -/

/-- The $i$-th standard basis vector $e_i \in \mathbb{F}_2^n$. -/
def stdBasisVec (n : ℕ) (i : Fin n) : BinaryCube n :=
  fun j ↦ if j = i then 1 else 0

@[simp]
theorem stdBasisVec_apply_same {n : ℕ} (i : Fin n) : stdBasisVec n i i = 1 := by
  simp [stdBasisVec]

theorem stdBasisVec_apply_of_ne {n : ℕ} {i j : Fin n} (hji : j ≠ i) :
    stdBasisVec n i j = 0 := by
  simp [stdBasisVec, hji]

private lemma zmod_two_eq_one_of_ne_zero' {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private lemma filter_hammingNorm_eq_one (n : ℕ) :
    Finset.univ.filter (fun y : BinaryCube n ↦ hammingNorm y = 1) =
      Finset.univ.image (stdBasisVec n) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hy
    rw [hammingNorm, Finset.card_eq_one] at hy
    obtain ⟨i, hi⟩ := hy
    refine ⟨i, funext fun j ↦ ?_⟩
    have hj : y j ≠ 0 ↔ j = i := by
      have := Finset.ext_iff.mp hi j
      simpa using this
    by_cases hji : j = i
    · subst hji
      rw [stdBasisVec_apply_same, zmod_two_eq_one_of_ne_zero' (hj.mpr rfl)]
    · rw [stdBasisVec_apply_of_ne hji]
      exact (not_ne_iff.mp (mt hj.mp hji)).symm
  · rintro ⟨i, rfl⟩
    have hflt : Finset.univ.filter (fun j : Fin n ↦ stdBasisVec n i j ≠ 0) = {i} := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [stdBasisVec_apply_of_ne hji, hji]
    rw [hammingNorm, hflt, Finset.card_singleton]

private lemma stdBasisVec_injective (n : ℕ) : Function.Injective (stdBasisVec n) := by
  intro i j hij
  by_contra hne
  have h := congrFun hij i
  rw [stdBasisVec_apply_same, stdBasisVec_apply_of_ne hne] at h
  exact one_ne_zero h

/-- Coordinate-flip representation of the Hamming cube adjacency operator:
$(A h)(x) = \sum_{i=1}^n h(x + e_i)$. -/
theorem cubeAdjOp_eq_sum_single {n : ℕ} (h : BinaryCube n → ℝ) (x : BinaryCube n) :
    cubeAdjOp n h x = ∑ i : Fin n, h (x + stdBasisVec n i) := by
  rw [← fourierConv_levelIndicator_one, fourierConv_def]
  simp only [levelIndicator_def, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    filter_hammingNorm_eq_one]
  exact Finset.sum_image fun i _ j _ hij ↦ stdBasisVec_injective n hij

private lemma hammingNorm_add_stdBasisVec_of_eq_zero {n : ℕ} (x : BinaryCube n) {i : Fin n}
    (hxi : x i = 0) :
    hammingNorm (x + stdBasisVec n i) = hammingNorm x + 1 := by
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ x j ≠ 0
  have hiS : i ∉ S := by simp [S, hxi]
  have hflt :
      Finset.univ.filter (fun j : Fin n ↦ (x + stdBasisVec n i) j ≠ 0) = insert i S := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S]
    change x j + stdBasisVec n i j ≠ 0 ↔ j = i ∨ x j ≠ 0
    by_cases hji : j = i
    · subst hji; simp [hxi]
    · simp [stdBasisVec_apply_of_ne hji, hji]
  change (Finset.univ.filter (fun j : Fin n ↦ (x + stdBasisVec n i) j ≠ 0)).card = S.card + 1
  rw [hflt, Finset.card_insert_of_notMem hiS]

private lemma hammingNorm_add_stdBasisVec_of_ne_zero {n : ℕ} (x : BinaryCube n) {i : Fin n}
    (hxi : x i ≠ 0) :
    hammingNorm (x + stdBasisVec n i) + 1 = hammingNorm x := by
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ x j ≠ 0
  have hiS : i ∈ S := by simp [S, hxi]
  have hxi1 : x i = 1 := zmod_two_eq_one_of_ne_zero' hxi
  have hflt :
      Finset.univ.filter (fun j : Fin n ↦ (x + stdBasisVec n i) j ≠ 0) = S.erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
    change x j + stdBasisVec n i j ≠ 0 ↔ j ≠ i ∧ x j ≠ 0
    by_cases hji : j = i
    · subst hji
      simp [hxi1, CharTwo.add_self_eq_zero (1 : ZMod 2)]
    · simp [stdBasisVec_apply_of_ne hji, hji]
  change (Finset.univ.filter (fun j : Fin n ↦ (x + stdBasisVec n i) j ≠ 0)).card + 1 = S.card
  rw [hflt, Finset.card_erase_add_one hiS]

/-- **Radial Step Formula (Section 4, lines 360–361)**:
A vertex $x \in \mathbb{F}_2^n$ at level $k = |x|$ has $n - k$ neighbors at level $k + 1$ and $k$
neighbors at level $k - 1$; consequently, for any radial function $z \mapsto F(|z|)$,
$(A(F \circ |\cdot|))(x) = (n - |x|) F(|x| + 1) + |x| F(|x| - 1)$. -/
theorem cubeAdjOp_radial {n : ℕ} (F : ℤ → ℝ) (x : BinaryCube n) :
    cubeAdjOp n (fun z ↦ F (hammingNorm z : ℤ)) x =
      ((n : ℝ) - (hammingNorm x : ℝ)) * F ((hammingNorm x : ℤ) + 1) +
        (hammingNorm x : ℝ) * F ((hammingNorm x : ℤ) - 1) := by
  rw [cubeAdjOp_eq_sum_single]
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
  rw [← Finset.sum_add_sum_compl S]
  have hS :
      ∑ i ∈ S, F (hammingNorm (x + stdBasisVec n i) : ℤ) =
        (hammingNorm x : ℝ) * F ((hammingNorm x : ℤ) - 1) := by
    have hcongr :
        ∑ i ∈ S, F (hammingNorm (x + stdBasisVec n i) : ℤ) =
          ∑ _i ∈ S, F ((hammingNorm x : ℤ) - 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hstep := hammingNorm_add_stdBasisVec_of_ne_zero x (Finset.mem_filter.mp hi).2
      have hZ : (hammingNorm (x + stdBasisVec n i) : ℤ) = (hammingNorm x : ℤ) - 1 := by omega
      rw [hZ]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]; rfl
  have hSc :
      ∑ i ∈ Sᶜ, F (hammingNorm (x + stdBasisVec n i) : ℤ) =
        ((n : ℝ) - (hammingNorm x : ℝ)) * F ((hammingNorm x : ℤ) + 1) := by
    have hcongr :
        ∑ i ∈ Sᶜ, F (hammingNorm (x + stdBasisVec n i) : ℤ) =
          ∑ _i ∈ Sᶜ, F ((hammingNorm x : ℤ) + 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hxi : x i = 0 := by
        simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_not] at hi
        exact hi
      have hstep := hammingNorm_add_stdBasisVec_of_eq_zero x hxi
      have hZ : (hammingNorm (x + stdBasisVec n i) : ℤ) = (hammingNorm x : ℤ) + 1 := by omega
      rw [hZ]
    have hle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    have hcard : (Sᶜ.card : ℝ) = (n : ℝ) - (hammingNorm x : ℝ) := by
      rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hle]; rfl
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hS, hSc, add_comm]

/-- 1D radial walk recurrence on levels $k \in \mathbb{Z}$ computing $(A^m L_s)(x)$ at level
$k = |x|$. -/
def levelWalkRec (n : ℕ) : ℕ → ℤ → ℤ → ℝ
  | 0, k, s => if k = s then 1 else 0
  | m + 1, k, s =>
    ((n : ℝ) - (k : ℝ)) * levelWalkRec n m (k + 1) s + (k : ℝ) * levelWalkRec n m (k - 1) s

@[simp] theorem levelWalkRec_zero (n : ℕ) (k s : ℤ) :
    levelWalkRec n 0 k s = if k = s then 1 else 0 := rfl

@[simp] theorem levelWalkRec_succ (n m : ℕ) (k s : ℤ) :
    levelWalkRec n (m + 1) k s =
      ((n : ℝ) - (k : ℝ)) * levelWalkRec n m (k + 1) s +
        (k : ℝ) * levelWalkRec n m (k - 1) s := rfl

/-- For every $m, s \in \mathbb{N}$ and $x \in \mathbb{F}_2^n$,
$(A^m L_s)(x) = \mathrm{levelWalkRec}\,n\,m\,|x|\,s$. -/
theorem iterate_cubeAdjOp_levelIndicator (n m s : ℕ) (x : BinaryCube n) :
    (cubeAdjOp n)^[m] (levelIndicator n s) x = levelWalkRec n m (hammingNorm x : ℤ) (s : ℤ) := by
  induction m generalizing x with
  | zero => simp [levelIndicator_def, Nat.cast_inj]
  | succ m ih =>
    rw [Function.iterate_succ_apply', show (cubeAdjOp n)^[m] (levelIndicator n s) =
      fun z ↦ levelWalkRec n m (hammingNorm z : ℤ) (s : ℤ) from funext ih,
      cubeAdjOp_radial (fun k ↦ levelWalkRec n m k (s : ℤ))]
    simp [levelWalkRec_succ]

/-- Number $P_{r, m, j}$ of length-$m$ walks on the Hamming cube $\mathbb{F}_2^n$ starting at a
given vertex in level $r$ and ending in level $r + j$ (Section 4, line 338). -/
def levelWalkCount (n : ℕ) (r : ℤ) (m : ℕ) (j : ℤ) : ℝ := levelWalkRec n m r (r + j)

theorem levelWalkCount_def (n : ℕ) (r : ℤ) (m : ℕ) (j : ℤ) :
    levelWalkCount n r m j = levelWalkRec n m r (r + j) := rfl

/-- At any vertex $x \in \mathbb{F}_2^n$ with $|x| = r$, $(A^m L_s)(x) = P_{r, m, s - r}$. -/
theorem iterate_cubeAdjOp_levelIndicator_eq_levelWalkCount {n m r : ℕ} (s : ℕ) {x : BinaryCube n}
    (hx : hammingNorm x = r) :
    (cubeAdjOp n)^[m] (levelIndicator n s) x = levelWalkCount n (r : ℤ) m ((s : ℤ) - (r : ℤ)) := by
  rw [iterate_cubeAdjOp_levelIndicator, hx, levelWalkCount_def, add_sub_cancel]

/-- Nonnegativity of `levelWalkRec n m k s` for $0 \le k \le n$. -/
theorem levelWalkRec_nonneg {n : ℕ} (m : ℕ) {k : ℤ} (hk0 : 0 ≤ k) (hkn : k ≤ (n : ℤ)) (s : ℤ) :
    0 ≤ levelWalkRec n m k s := by
  induction m generalizing k with
  | zero => simp only [levelWalkRec]; split_ifs <;> norm_num
  | succ m ih =>
    rw [levelWalkRec]
    have h1 : 0 ≤ ((n : ℝ) - (k : ℝ)) * levelWalkRec n m (k + 1) s := by
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · simp
      · exact mul_nonneg (by exact_mod_cast sub_nonneg.mpr hkn) (ih (by omega) (by omega))
    have h2 : 0 ≤ (k : ℝ) * levelWalkRec n m (k - 1) s := by
      rcases eq_or_lt_of_le hk0 with h0 | hgt
      · subst h0; simp
      · exact mul_nonneg (by exact_mod_cast hk0) (ih (by omega) (by omega))
    exact add_nonneg h1 h2

theorem iterate_cubeAdjOp_add {n : ℕ} (m : ℕ) (f g : BinaryCube n → ℝ) (x : BinaryCube n) :
    (cubeAdjOp n)^[m] (fun y ↦ f y + g y) x =
      (cubeAdjOp n)^[m] f x + (cubeAdjOp n)^[m] g x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (cubeAdjOp n)^[m] (fun y ↦ f y + g y) =
        fun y ↦ (cubeAdjOp n)^[m] f y + (cubeAdjOp n)^[m] g y from funext ih]
    simp only [cubeAdjOp_def, mul_add, Finset.sum_add_distrib]

/-- The finite set of length-$m$ walks on the Hamming cube $\mathbb{F}_2^n$ (adjacent steps having
Hamming distance $1$) starting at $x$ and ending in level $s$ (Section 4, lines 326–339). -/
def cubeWalksToLevel (n m s : ℕ) (x : BinaryCube n) : Finset (Fin (m + 1) → BinaryCube n) :=
  Finset.univ.filter fun w ↦
    w 0 = x ∧ (∀ i : Fin m, hammingDist (w i.castSucc) (w i.succ) = 1) ∧
      hammingNorm (w (Fin.last m)) = s

/-- **Walk-Counting Interpretation of $A^m L_s$ (Section 4, lines 326–332)**:
$(A^m L_s)(x)$ equals the exact number of length-$m$ walks on the Hamming cube starting at $x$
and terminating in level $s$. -/
theorem iterate_cubeAdjOp_levelIndicator_eq_card_walks (n m s : ℕ) (x : BinaryCube n) :
    (cubeAdjOp n)^[m] (levelIndicator n s) x = ((cubeWalksToLevel n m s x).card : ℝ) := by
  induction m generalizing x with
  | zero =>
    by_cases hxs : hammingNorm x = s
    · have hflt : cubeWalksToLevel n 0 s x = {fun _ ↦ x} := by
        ext w
        simp only [cubeWalksToLevel, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hw0, _, _⟩
          funext i
          rw [Fin.eq_zero i]
          exact hw0
        · rintro rfl
          refine ⟨rfl, fun i ↦ Fin.elim0 i, hxs⟩
      simp [levelIndicator_def, hxs, hflt]
    · have hflt : cubeWalksToLevel n 0 s x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        simp only [cubeWalksToLevel, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hxs (hw.1 ▸ hw.2.2)
      simp [levelIndicator_def, hxs, hflt]
  | succ m ih =>
    rw [Function.iterate_succ_apply', cubeAdjOp_def]
    simp_rw [ih]
    have hcard :
        (cubeWalksToLevel n (m + 1) s x).card =
          ∑ y ∈ Finset.univ.filter (fun y : BinaryCube n ↦ hammingNorm (x + y) = 1),
            (cubeWalksToLevel n m s y).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun w _ ↦ ⟨w 1, fun j : Fin (m + 1) ↦ w j.succ⟩) ?_ ?_ ?_
      · intro w hw
        simp only [cubeWalksToLevel, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨hw0, hadj, hlast⟩ := hw
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, cubeWalksToLevel]
        refine ⟨?_, rfl, fun i ↦ hadj i.succ, hlast⟩
        have hstep := hadj 0
        rw [Fin.castSucc_zero, hw0, Fin.succ_zero_eq_one, hammingDist_eq_hammingNorm_add] at hstep
        exact hstep
      · intro w₁ hw₁ w₂ hw₂ h
        have htail : (fun j : Fin (m + 1) ↦ w₁ j.succ) = (fun j : Fin (m + 1) ↦ w₂ j.succ) :=
          eq_of_heq (Sigma.mk.inj h).2
        simp only [cubeWalksToLevel, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
        funext i
        refine Fin.cases ?_ (fun j ↦ congrFun htail j) i
        exact hw₁.1.trans hw₂.1.symm
      · rintro ⟨y, w'⟩ hyw
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
          cubeWalksToLevel] at hyw
        obtain ⟨hxy, hw'0, hw'adj, hw'last⟩ := hyw
        refine ⟨Fin.cons x w', ?_, ?_⟩
        · simp only [cubeWalksToLevel, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simp, fun i ↦ ?_, by rw [← Fin.succ_last, Fin.cons_succ]; exact hw'last⟩
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one,
              hw'0, hammingDist_eq_hammingNorm_add, hxy]
          · simpa [Fin.castSucc_succ, Fin.cons_succ] using hw'adj j
        · refine Sigma.ext (by simp [hw'0]) (heq_of_eq ?_)
          funext j
          simp
    rw [hcard, Nat.cast_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : BinaryCube n ↦ hammingNorm (x + y) = 1)]
    have hzero :
        ∑ y ∈ Finset.univ.filter (fun y : BinaryCube n ↦ ¬hammingNorm (x + y) = 1),
          cubeAdjMatrix n x y * ((cubeWalksToLevel n m s y).card : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hne : hammingNorm (x + y) ≠ 1 := (Finset.mem_filter.mp hy).2
      simp [cubeAdjMatrix, hne]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have heq : hammingNorm (x + y) = 1 := (Finset.mem_filter.mp hy).2
    simp [cubeAdjMatrix, heq]

/-- At any vertex $x \in \mathbb{F}_2^n$ with $|x| = r$, the walk count $P_{r, m, s - r}$ equals
the exact cardinality of `cubeWalksToLevel n m s x` (Section 4, lines 338–339). -/
theorem levelWalkCount_eq_card_walks {n m r s : ℕ} {x : BinaryCube n} (hx : hammingNorm x = r) :
    levelWalkCount n (r : ℤ) m ((s : ℤ) - (r : ℤ)) = ((cubeWalksToLevel n m s x).card : ℝ) := by
  rw [← iterate_cubeAdjOp_levelIndicator_eq_levelWalkCount s hx,
    iterate_cubeAdjOp_levelIndicator_eq_card_walks]

/-- **Bipartiteness / Parity Vanishing (Section 4, lines 333–334)**:
Because every step changes the level parity by $1$, `levelWalkRec n m k s = 0` whenever
$m + k + s$ is odd. -/
theorem levelWalkRec_eq_zero_of_parity (n m : ℕ) (k s : ℤ) (h : ((m : ℤ) + k + s) % 2 ≠ 0) :
    levelWalkRec n m k s = 0 := by
  induction m generalizing k with
  | zero =>
    simp only [levelWalkRec, ite_eq_right_iff]
    rintro rfl
    omega
  | succ m ih =>
    rw [levelWalkRec, ih (k + 1) (by omega), ih (k - 1) (by omega)]
    ring

/-- **Equation (10) (`\label{eq:bound_by_num_walks}`, lines 341–343)**:
For every $x \in \mathbb{F}_2^n$ and $1 \le r$,
$A^m(L_r + L_{r-1})(x) \ge P_{r, m, -1} L_r(x) + P_{r-1, m, 1} L_{r-1}(x)$. -/
theorem bound_by_num_walks {n m r : ℕ} (hr : 1 ≤ r) (x : BinaryCube n) :
    levelWalkCount n (r : ℤ) m (-1) * levelIndicator n r x +
        levelWalkCount n ((r - 1 : ℕ) : ℤ) m 1 * levelIndicator n (r - 1) x ≤
      (cubeAdjOp n)^[m] (ourGammaHat n r) x := by
  have hsplit :
      (cubeAdjOp n)^[m] (ourGammaHat n r) x =
        (cubeAdjOp n)^[m] (levelIndicator n r) x +
          (cubeAdjOp n)^[m] (levelIndicator n (r - 1)) x :=
    iterate_cubeAdjOp_add m (levelIndicator n r) (levelIndicator n (r - 1)) x
  rw [hsplit]
  have hle : hammingNorm x ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hnn_r : 0 ≤ (cubeAdjOp n)^[m] (levelIndicator n r) x := by
    rw [iterate_cubeAdjOp_levelIndicator]
    exact levelWalkRec_nonneg m (Nat.cast_nonneg _) (by exact_mod_cast hle) (r : ℤ)
  have hnn_r1 : 0 ≤ (cubeAdjOp n)^[m] (levelIndicator n (r - 1)) x := by
    rw [iterate_cubeAdjOp_levelIndicator]
    exact levelWalkRec_nonneg m (Nat.cast_nonneg _) (by exact_mod_cast hle) ((r - 1 : ℕ) : ℤ)
  by_cases hxr : hammingNorm x = r
  · have hxr1 : hammingNorm x ≠ r - 1 := by omega
    have hLr : levelIndicator n r x = 1 := by simp [levelIndicator_def, hxr]
    have hLr1 : levelIndicator n (r - 1) x = 0 := by simp [levelIndicator_def, hxr1]
    rw [hLr, hLr1, mul_one, mul_zero, add_zero,
      iterate_cubeAdjOp_levelIndicator_eq_levelWalkCount (r - 1) hxr]
    have hsub : ((r - 1 : ℕ) : ℤ) - (r : ℤ) = -1 := by omega
    rw [hsub]; linarith
  · by_cases hxr1 : hammingNorm x = r - 1
    · have hLr : levelIndicator n r x = 0 := by simp [levelIndicator_def, hxr]
      have hLr1 : levelIndicator n (r - 1) x = 1 := by simp [levelIndicator_def, hxr1]
      rw [hLr, hLr1, mul_zero, mul_one, zero_add,
        iterate_cubeAdjOp_levelIndicator_eq_levelWalkCount r hxr1]
      have hsub : (r : ℤ) - ((r - 1 : ℕ) : ℤ) = 1 := by omega
      rw [hsub]; linarith
    · have hLr : levelIndicator n r x = 0 := by simp [levelIndicator_def, hxr]
      have hLr1 : levelIndicator n (r - 1) x = 0 := by simp [levelIndicator_def, hxr1]
      rw [hLr, hLr1, mul_zero, mul_zero, add_zero]; linarith

/-- When $m$ is odd, Equation (10) holds with equality on levels $\{r, r - 1\}$ because walks of
odd length on the bipartite Hamming cube cannot return to the same parity level (lines 333–334). -/
theorem bound_by_num_walks_eq_of_odd {n m r : ℕ} (hm : Odd m) (hr : 1 ≤ r) {x : BinaryCube n}
    (hx : hammingNorm x = r ∨ hammingNorm x = r - 1) :
    (cubeAdjOp n)^[m] (ourGammaHat n r) x =
      levelWalkCount n (r : ℤ) m (-1) * levelIndicator n r x +
        levelWalkCount n ((r - 1 : ℕ) : ℤ) m 1 * levelIndicator n (r - 1) x := by
  obtain ⟨t, rfl⟩ := hm
  rw [show ourGammaHat n r = fun y ↦ levelIndicator n r y + levelIndicator n (r - 1) y from
    funext (ourGammaHat_def n r), iterate_cubeAdjOp_add]
  rcases hx with hxr | hxr1
  · have hxr1 : hammingNorm x ≠ r - 1 := by omega
    have hLr : levelIndicator n r x = 1 := by simp [levelIndicator_def, hxr]
    have hLr1 : levelIndicator n (r - 1) x = 0 := by simp [levelIndicator_def, hxr1]
    have hzero : (cubeAdjOp n)^[2 * t + 1] (levelIndicator n r) x = 0 := by
      rw [iterate_cubeAdjOp_levelIndicator, hxr]
      exact levelWalkRec_eq_zero_of_parity n (2 * t + 1) (r : ℤ) (r : ℤ) (by omega)
    rw [hzero, zero_add, hLr, hLr1, mul_one, mul_zero, add_zero,
      iterate_cubeAdjOp_levelIndicator_eq_levelWalkCount (r - 1) hxr]
    have hsub : ((r - 1 : ℕ) : ℤ) - (r : ℤ) = -1 := by omega
    rw [hsub]
  · have hxr : hammingNorm x ≠ r := by omega
    have hLr : levelIndicator n r x = 0 := by simp [levelIndicator_def, hxr]
    have hLr1 : levelIndicator n (r - 1) x = 1 := by simp [levelIndicator_def, hxr1]
    have hzero : (cubeAdjOp n)^[2 * t + 1] (levelIndicator n (r - 1)) x = 0 := by
      rw [iterate_cubeAdjOp_levelIndicator, hxr1]
      exact levelWalkRec_eq_zero_of_parity n (2 * t + 1) ((r - 1 : ℕ) : ℤ) ((r - 1 : ℕ) : ℤ)
        (by omega)
    rw [hzero, add_zero, hLr, hLr1, mul_zero, mul_one, zero_add,
      iterate_cubeAdjOp_levelIndicator_eq_levelWalkCount r hxr1]
    have hsub : (r : ℤ) - ((r - 1 : ℕ) : ℤ) = 1 := by omega
    rw [hsub]

/-! ### 5. Exact Non-Asymptotic Walk-Count Sandwich (Proof of Proposition 2, lines 360–386) -/

/-- `levelWalkRec n m k s = 0` whenever $s - k < -m$ or $s - k > m$, since each step changes the
level by at most $1$. -/
theorem levelWalkRec_eq_zero_of_lt_or_gt (n m : ℕ) (k s : ℤ)
    (h : s - k < -(m : ℤ) ∨ (m : ℤ) < s - k) :
    levelWalkRec n m k s = 0 := by
  induction m generalizing k with
  | zero =>
    simp only [levelWalkRec, ite_eq_right_iff]
    rintro rfl
    omega
  | succ m ih =>
    rw [levelWalkRec, ih (k + 1) (by omega), ih (k - 1) (by omega)]
    ring

/-- Reparameterization of `levelWalkRec` by the number $u$ of up steps and $v$ of down steps,
where $m = u + v$ and $s = k + u - v$. -/
def upDownWalkCount (n : ℕ) (k : ℤ) (u v : ℕ) : ℝ :=
  levelWalkRec n (u + v) k (k + (u : ℤ) - (v : ℤ))

private lemma upDownWalkCount_nonneg {n : ℕ} {k : ℤ} (hk0 : 0 ≤ k) (hkn : k ≤ (n : ℤ))
    (u v : ℕ) : 0 ≤ upDownWalkCount n k u v :=
  levelWalkRec_nonneg (u + v) hk0 hkn _

@[simp]
theorem upDownWalkCount_zero_zero (n : ℕ) (k : ℤ) : upDownWalkCount n k 0 0 = 1 := by
  simp [upDownWalkCount, levelWalkRec]

theorem upDownWalkCount_zero_succ (n : ℕ) (k : ℤ) (v : ℕ) :
    upDownWalkCount n k 0 (v + 1) = (k : ℝ) * upDownWalkCount n (k - 1) 0 v := by
  simp only [upDownWalkCount, zero_add, Nat.cast_zero, add_zero]
  rw [levelWalkRec, levelWalkRec_eq_zero_of_lt_or_gt n v (k + 1) (k - ↑(v + 1)) (by omega),
    mul_zero, zero_add]
  congr 2; push_cast; ring

theorem upDownWalkCount_succ_zero (n : ℕ) (k : ℤ) (u : ℕ) :
    upDownWalkCount n k (u + 1) 0 = ((n : ℝ) - (k : ℝ)) * upDownWalkCount n (k + 1) u 0 := by
  simp only [upDownWalkCount, add_zero, Nat.cast_zero, sub_zero]
  rw [levelWalkRec, levelWalkRec_eq_zero_of_lt_or_gt n u (k - 1) (k + ↑(u + 1)) (by omega),
    mul_zero, add_zero]
  congr 2; push_cast; ring

theorem upDownWalkCount_succ_succ (n : ℕ) (k : ℤ) (u v : ℕ) :
    upDownWalkCount n k (u + 1) (v + 1) =
      ((n : ℝ) - (k : ℝ)) * upDownWalkCount n (k + 1) u (v + 1) +
        (k : ℝ) * upDownWalkCount n (k - 1) (u + 1) v := by
  simp only [upDownWalkCount]
  rw [show u + 1 + (v + 1) = (u + v + 1) + 1 by omega, levelWalkRec]
  congr 1
  · congr 1
    have h1 : u + v + 1 = u + (v + 1) := by omega
    have h2 : k + ↑(u + 1) - ↑(v + 1) = (k + 1) + (u : ℤ) - ↑(v + 1) := by push_cast; ring
    rw [h1, h2]
  · congr 1
    have h1 : u + v + 1 = u + 1 + v := by omega
    have h2 : k + ↑(u + 1) - ↑(v + 1) = (k - 1) + ↑(u + 1) - (v : ℤ) := by push_cast; ring
    rw [h1, h2]

/-- **Exact Non-Asymptotic Walk-Count Sandwich (Proof of Proposition 2, lines 360–380)**:
For any $u, v \in \mathbb{N}$ (representing $u$ steps up and $v$ steps down, with $u + v \le m$)
and any starting level $k \in \mathbb{Z}$ with $r - m + u + v \le k$ and $k + u + v \le r + m$,
where $m \le r$ and $r + m \le n$, the walk count $\mathrm{upDownWalkCount}\,n\,k\,u\,v$ satisfies:
$$\binom{u + v}{v} (n - r - m)^u (r - m)^v \le \mathrm{upDownWalkCount}\,n\,k\,u\,v \le
  \binom{u + v}{v} (n - r + m)^u (r + m)^v.$$ -/
theorem upDownWalkCount_sandwich {n : ℕ} {r m : ℤ} (hmr : m ≤ r) (hrmn : r + m ≤ (n : ℤ))
    (u v : ℕ) {k : ℤ} (hrk : r - m + (u : ℤ) + (v : ℤ) ≤ k)
    (hkr : k + (u : ℤ) + (v : ℤ) ≤ r + m) :
    ((u + v).choose v : ℝ) * ((n : ℝ) - (r : ℝ) - (m : ℝ)) ^ u * ((r : ℝ) - (m : ℝ)) ^ v ≤
        upDownWalkCount n k u v ∧
      upDownWalkCount n k u v ≤
        ((u + v).choose v : ℝ) * ((n : ℝ) - (r : ℝ) + (m : ℝ)) ^ u * ((r : ℝ) + (m : ℝ)) ^ v := by
  have hlow_up : (0 : ℝ) ≤ (n : ℝ) - (r : ℝ) - (m : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) ≤ (n : ℤ) - r - m)
  have hlow_dn : (0 : ℝ) ≤ (r : ℝ) - (m : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) ≤ r - m)
  induction u generalizing v k with
  | zero =>
    induction v generalizing k with
    | zero => simp
    | succ v ihv =>
      rw [upDownWalkCount_zero_succ]
      simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero]
      have hk_low : (r : ℝ) - (m : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by omega : r - m ≤ k)
      have hk_high : (k : ℝ) ≤ (r : ℝ) + (m : ℝ) := by
        exact_mod_cast (by omega : k ≤ r + m)
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := hlow_dn.trans hk_low
      obtain ⟨h1, h2⟩ := ihv (k := k - 1) (by omega) (by omega)
      simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero] at h1 h2
      have hnn : 0 ≤ upDownWalkCount n (k - 1) 0 v := (pow_nonneg hlow_dn v).trans h1
      refine ⟨by rw [pow_succ']; exact mul_le_mul hk_low h1 (pow_nonneg hlow_dn v) hk_nn,
        by rw [pow_succ']; exact mul_le_mul hk_high h2 hnn (hk_nn.trans hk_high)⟩
  | succ u ihu =>
    induction v generalizing k with
    | zero =>
      rw [upDownWalkCount_succ_zero]
      simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one]
      have hnk_low : (n : ℝ) - (r : ℝ) - (m : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
        exact_mod_cast (by omega : (n : ℤ) - r - m ≤ (n : ℤ) - k)
      have hnk_high : (n : ℝ) - (k : ℝ) ≤ (n : ℝ) - (r : ℝ) + (m : ℝ) := by
        exact_mod_cast (by omega : (n : ℤ) - k ≤ (n : ℤ) - r + m)
      have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := hlow_up.trans hnk_low
      obtain ⟨h1, h2⟩ := ihu 0 (k := k + 1) (by omega) (by omega)
      simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one] at h1 h2
      have hnn : 0 ≤ upDownWalkCount n (k + 1) u 0 := (pow_nonneg hlow_up u).trans h1
      refine ⟨by rw [pow_succ']; exact mul_le_mul hnk_low h1 (pow_nonneg hlow_up u) hnk_nn,
        by rw [pow_succ']; exact mul_le_mul hnk_high h2 hnn (hnk_nn.trans hnk_high)⟩
    | succ v ihv =>
      rw [upDownWalkCount_succ_succ]
      have hnk_low : (n : ℝ) - (r : ℝ) - (m : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
        exact_mod_cast (by omega : (n : ℤ) - r - m ≤ (n : ℤ) - k)
      have hnk_high : (n : ℝ) - (k : ℝ) ≤ (n : ℝ) - (r : ℝ) + (m : ℝ) := by
        exact_mod_cast (by omega : (n : ℤ) - k ≤ (n : ℤ) - r + m)
      have hk_low : (r : ℝ) - (m : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by omega : r - m ≤ k)
      have hk_high : (k : ℝ) ≤ (r : ℝ) + (m : ℝ) := by
        exact_mod_cast (by omega : k ≤ r + m)
      have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := hlow_up.trans hnk_low
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := hlow_dn.trans hk_low
      obtain ⟨hl1, hu1⟩ := ihu (v + 1) (k := k + 1) (by omega) (by omega)
      obtain ⟨hl2, hu2⟩ := ihv (k := k - 1) (by omega) (by omega)
      have hnn1 : 0 ≤ upDownWalkCount n (k + 1) u (v + 1) := (by positivity : (0 : ℝ) ≤ _).trans hl1
      have hnn2 : 0 ≤ upDownWalkCount n (k - 1) (u + 1) v := (by positivity : (0 : ℝ) ≤ _).trans hl2
      have hchoose :
          ((u + 1 + (v + 1)).choose (v + 1) : ℝ) =
            ((u + (v + 1)).choose (v + 1) : ℝ) + ((u + 1 + v).choose v : ℝ) := by
        have hnat : (u + 1 + (v + 1)).choose (v + 1) =
            (u + (v + 1)).choose (v + 1) + (u + 1 + v).choose v := by
          rw [show u + 1 + (v + 1) = (u + v + 1) + 1 by omega,
            show u + (v + 1) = u + v + 1 by omega,
            show u + 1 + v = u + v + 1 by omega,
            Nat.choose_succ_succ' (u + v + 1) v, add_comm]
        exact_mod_cast hnat
      rw [hchoose]
      refine ⟨?_, ?_⟩
      · calc (((u + (v + 1)).choose (v + 1) : ℝ) + ((u + 1 + v).choose v : ℝ)) *
              ((n : ℝ) - (r : ℝ) - (m : ℝ)) ^ (u + 1) * ((r : ℝ) - (m : ℝ)) ^ (v + 1)
            = ((n : ℝ) - (r : ℝ) - (m : ℝ)) *
                (((u + (v + 1)).choose (v + 1) : ℝ) *
                  ((n : ℝ) - (r : ℝ) - (m : ℝ)) ^ u * ((r : ℝ) - (m : ℝ)) ^ (v + 1)) +
              ((r : ℝ) - (m : ℝ)) *
                (((u + 1 + v).choose v : ℝ) *
                  ((n : ℝ) - (r : ℝ) - (m : ℝ)) ^ (u + 1) * ((r : ℝ) - (m : ℝ)) ^ v) := by
              simp only [pow_succ']; ring
          _ ≤ ((n : ℝ) - (k : ℝ)) * upDownWalkCount n (k + 1) u (v + 1) +
              (k : ℝ) * upDownWalkCount n (k - 1) (u + 1) v :=
              add_le_add (mul_le_mul hnk_low hl1 (by positivity) hnk_nn)
                (mul_le_mul hk_low hl2 (by positivity) hk_nn)
      · calc ((n : ℝ) - (k : ℝ)) * upDownWalkCount n (k + 1) u (v + 1) +
              (k : ℝ) * upDownWalkCount n (k - 1) (u + 1) v
            ≤ ((n : ℝ) - (r : ℝ) + (m : ℝ)) *
                (((u + (v + 1)).choose (v + 1) : ℝ) *
                  ((n : ℝ) - (r : ℝ) + (m : ℝ)) ^ u * ((r : ℝ) + (m : ℝ)) ^ (v + 1)) +
              ((r : ℝ) + (m : ℝ)) *
                (((u + 1 + v).choose v : ℝ) *
                  ((n : ℝ) - (r : ℝ) + (m : ℝ)) ^ (u + 1) * ((r : ℝ) + (m : ℝ)) ^ v) :=
              add_le_add (mul_le_mul hnk_high hu1 hnn1 (hnk_nn.trans hnk_high))
                (mul_le_mul hk_high hu2 hnn2 (hk_nn.trans hk_high))
          _ = (((u + (v + 1)).choose (v + 1) : ℝ) + ((u + 1 + v).choose v : ℝ)) *
                ((n : ℝ) - (r : ℝ) + (m : ℝ)) ^ (u + 1) * ((r : ℝ) + (m : ℝ)) ^ (v + 1) := by
              simp only [pow_succ']; ring

/-- Specialization of `upDownWalkCount_sandwich` to
$P_{r, m, j} = \mathrm{levelWalkCount}\,n\,r\,m\,j$ at $k = r$ with $u + v = m$ and $u - v = j$
(Section 4, display lines 377–386). -/
theorem levelWalkCount_sandwich {n m u v : ℕ} {r j : ℤ}
    (hmr : (m : ℤ) ≤ r) (hrmn : r + (m : ℤ) ≤ (n : ℤ))
    (huv : u + v = m) (hj : (u : ℤ) - (v : ℤ) = j) :
    (m.choose v : ℝ) * ((n : ℝ) - (r : ℝ) - (m : ℝ)) ^ u * ((r : ℝ) - (m : ℝ)) ^ v ≤
        levelWalkCount n r m j ∧
      levelWalkCount n r m j ≤
        (m.choose v : ℝ) * ((n : ℝ) - (r : ℝ) + (m : ℝ)) ^ u * ((r : ℝ) + (m : ℝ)) ^ v := by
  have heq : levelWalkCount n r m j = upDownWalkCount n r u v := by
    rw [levelWalkCount_def, upDownWalkCount, huv, ← hj, add_sub_assoc]
  rw [heq]
  simpa [huv] using
    upDownWalkCount_sandwich hmr hrmn u v (k := r) (by omega) (by omega)

/-- Boundary-safe upper bound on `upDownWalkCount n k u v` valid for all $0 \le k \le n$ without
requiring $m \le r$ or $r + m \le n$: every visited level stays in $[0, n] \cap [r - m, r + m]$,
so up-steps have at most $\min(n, n - r + m)$ choices and down-steps at most $\min(n, r + m)$
choices. -/
theorem upDownWalkCount_le_of_mem_Icc {n : ℕ} {r m : ℤ}
    (u v : ℕ) {k : ℤ} (hk0 : 0 ≤ k) (hkn : k ≤ (n : ℤ))
    (hrk : r - m + (u : ℤ) + (v : ℤ) ≤ k) (hkr : k + (u : ℤ) + (v : ℤ) ≤ r + m) :
    upDownWalkCount n k u v ≤
      ((u + v).choose v : ℝ) *
        (min (n : ℝ) ((n : ℝ) - (r : ℝ) + (m : ℝ))) ^ u *
        (min (n : ℝ) ((r : ℝ) + (m : ℝ))) ^ v := by
  have hA_nn : 0 ≤ min (n : ℝ) ((n : ℝ) - (r : ℝ) + (m : ℝ)) := by
    refine le_min (Nat.cast_nonneg n) ?_
    exact_mod_cast (by omega : (0 : ℤ) ≤ (n : ℤ) - r + m)
  have hB_nn : 0 ≤ min (n : ℝ) ((r : ℝ) + (m : ℝ)) := by
    refine le_min (Nat.cast_nonneg n) ?_
    exact_mod_cast (by omega : (0 : ℤ) ≤ r + m)
  induction u generalizing v k with
  | zero =>
    induction v generalizing k with
    | zero => simp
    | succ v ihv =>
      rw [upDownWalkCount_zero_succ]
      simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero]
      rcases eq_or_lt_of_le hk0 with rfl | hk_pos
      · simp only [Int.cast_zero, zero_mul]; positivity
      · have hk_le : (k : ℝ) ≤ min (n : ℝ) ((r : ℝ) + (m : ℝ)) :=
          le_min (by exact_mod_cast hkn) (by exact_mod_cast (by omega : k ≤ r + m))
        have hrec := ihv (k := k - 1) (by omega) (by omega) (by omega) (by omega)
        simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero] at hrec
        have hnn : 0 ≤ upDownWalkCount n (k - 1) 0 v :=
          upDownWalkCount_nonneg (by omega) (by omega) 0 v
        rw [pow_succ']
        exact mul_le_mul hk_le hrec hnn hB_nn
  | succ u ihu =>
    induction v generalizing k with
    | zero =>
      rw [upDownWalkCount_succ_zero]
      simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one]
      rcases eq_or_lt_of_le hkn with rfl | hk_lt
      · simp only [Int.cast_natCast, sub_self, zero_mul]; positivity
      · have hnk_le : (n : ℝ) - (k : ℝ) ≤ min (n : ℝ) ((n : ℝ) - (r : ℝ) + (m : ℝ)) :=
          le_min (by exact_mod_cast (by omega : (n : ℤ) - k ≤ (n : ℤ)))
            (by exact_mod_cast (by omega : (n : ℤ) - k ≤ (n : ℤ) - r + m))
        have hrec := ihu 0 (k := k + 1) (by omega) (by omega) (by omega) (by omega)
        simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
          mul_one] at hrec
        have hnn : 0 ≤ upDownWalkCount n (k + 1) u 0 :=
          upDownWalkCount_nonneg (by omega) (by omega) u 0
        rw [pow_succ']
        exact mul_le_mul hnk_le hrec hnn hA_nn
    | succ v ihv =>
      rw [upDownWalkCount_succ_succ]
      have hchoose :
          ((u + 1 + (v + 1)).choose (v + 1) : ℝ) =
            ((u + (v + 1)).choose (v + 1) : ℝ) + ((u + 1 + v).choose v : ℝ) := by
        have hnat : (u + 1 + (v + 1)).choose (v + 1) =
            (u + (v + 1)).choose (v + 1) + (u + 1 + v).choose v := by
          rw [show u + 1 + (v + 1) = (u + v + 1) + 1 by omega,
            show u + (v + 1) = u + v + 1 by omega,
            show u + 1 + v = u + v + 1 by omega,
            Nat.choose_succ_succ' (u + v + 1) v, add_comm]
        exact_mod_cast hnat
      have hterm1 :
          ((n : ℝ) - (k : ℝ)) * upDownWalkCount n (k + 1) u (v + 1) ≤
            min (n : ℝ) ((n : ℝ) - (r : ℝ) + (m : ℝ)) *
              (((u + (v + 1)).choose (v + 1) : ℝ) *
                (min (n : ℝ) ((n : ℝ) - (r : ℝ) + (m : ℝ))) ^ u *
                (min (n : ℝ) ((r : ℝ) + (m : ℝ))) ^ (v + 1)) := by
        rcases eq_or_lt_of_le hkn with rfl | hk_lt
        · simp only [Int.cast_natCast, sub_self, zero_mul]; positivity
        · have hnk_le : (n : ℝ) - (k : ℝ) ≤ min (n : ℝ) ((n : ℝ) - (r : ℝ) + (m : ℝ)) :=
            le_min (by exact_mod_cast (by omega : (n : ℤ) - k ≤ (n : ℤ)))
              (by exact_mod_cast (by omega : (n : ℤ) - k ≤ (n : ℤ) - r + m))
          have hrec := ihu (v + 1) (k := k + 1) (by omega) (by omega) (by omega) (by omega)
          have hnn : 0 ≤ upDownWalkCount n (k + 1) u (v + 1) :=
            upDownWalkCount_nonneg (by omega) (by omega) u (v + 1)
          exact mul_le_mul hnk_le hrec hnn hA_nn
      have hterm2 :
          (k : ℝ) * upDownWalkCount n (k - 1) (u + 1) v ≤
            min (n : ℝ) ((r : ℝ) + (m : ℝ)) *
              (((u + 1 + v).choose v : ℝ) *
                (min (n : ℝ) ((n : ℝ) - (r : ℝ) + (m : ℝ))) ^ (u + 1) *
                (min (n : ℝ) ((r : ℝ) + (m : ℝ))) ^ v) := by
        rcases eq_or_lt_of_le hk0 with rfl | hk_pos
        · simp only [Int.cast_zero, zero_mul]; positivity
        · have hk_le : (k : ℝ) ≤ min (n : ℝ) ((r : ℝ) + (m : ℝ)) :=
            le_min (by exact_mod_cast hkn) (by exact_mod_cast (by omega : k ≤ r + m))
          have hrec := ihv (k := k - 1) (by omega) (by omega) (by omega) (by omega)
          have hnn : 0 ≤ upDownWalkCount n (k - 1) (u + 1) v :=
            upDownWalkCount_nonneg (by omega) (by omega) (u + 1) v
          exact mul_le_mul hk_le hrec hnn hB_nn
      rw [hchoose]
      calc ((n : ℝ) - (k : ℝ)) * upDownWalkCount n (k + 1) u (v + 1) +
            (k : ℝ) * upDownWalkCount n (k - 1) (u + 1) v
          ≤ _ := add_le_add hterm1 hterm2
        _ = (((u + (v + 1)).choose (v + 1) : ℝ) + ((u + 1 + v).choose v : ℝ)) *
              (min (n : ℝ) ((n : ℝ) - (r : ℝ) + (m : ℝ))) ^ (u + 1) *
              (min (n : ℝ) ((r : ℝ) + (m : ℝ))) ^ (v + 1) := by
            simp only [pow_succ']; ring

/-- Boundary-safe upper bound on $P_{r, m, j} = \mathrm{levelWalkCount}\,n\,r\,m\,j$ valid for all
$0 \le r \le n$ with $u + v = m$ and $u - v = j$. -/
theorem levelWalkCount_le_of_mem_Icc {n m u v : ℕ} {r j : ℤ}
    (hr0 : 0 ≤ r) (hrn : r ≤ (n : ℤ)) (huv : u + v = m) (hj : (u : ℤ) - (v : ℤ) = j) :
    levelWalkCount n r m j ≤
      (m.choose v : ℝ) *
        (min (n : ℝ) ((n : ℝ) - (r : ℝ) + (m : ℝ))) ^ u *
        (min (n : ℝ) ((r : ℝ) + (m : ℝ))) ^ v := by
  have heq : levelWalkCount n r m j = upDownWalkCount n r u v := by
    rw [levelWalkCount_def, upDownWalkCount, huv, ← hj, add_sub_assoc]
  rw [heq]
  simpa [huv] using
    upDownWalkCount_le_of_mem_Icc (r := r) (m := (m : ℤ)) u v hr0 hrn (by omega) (by omega)

end Papers.arxiv_2303_16619
