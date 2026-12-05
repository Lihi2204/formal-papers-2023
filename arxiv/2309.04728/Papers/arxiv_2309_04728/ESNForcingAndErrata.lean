module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Andrea Ceni, "Transitions in
   echo index and dependence on input repetitions", arXiv:2309.04728,
   https://arxiv.org/abs/2309.04728v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04728.SingleAttractorEcho
public import Papers.arxiv_2309_04728.EchoStateNetwork
public import Papers.arxiv_2309_04728.DiabolicObstruction
public import Papers.arxiv_2309_04728.MinimumEcho
public import Papers.arxiv_2309_04728.HyperbolicAttractor
public import Papers.arxiv_2309_04728.RunLengthSubshift
public import Papers.arxiv_2309_04728.EchoIndex
public import Papers.arxiv_2309_04728.SkewProduct

/-!
# ESN Large-Input Forcing and Source Discrepancy Counterexamples

This module formalizes the Section 3.1 large-amplitude echo state network (ESN) forcing
corollary and compiling counterexamples for the two mathematical errata identified in Peter
Ashwin and Andrea Ceni, *"Transitions in echo index and dependence on input repetitions"*,
`arXiv:2309.04728`, under standard Lean axioms:
- **Section 3.1 Large-Amplitude ESN Forcing**: when a leaky-integrator ESN receives a large
  input sequence $\mathbf{u} : \mathbb{Z} \to \mathbb{R}^p$ satisfying
  $\min_i |(W_{\mathrm{in}} u[k])_i| \ge \|W_r\|_\infty + M$ with
  $(1 - \tanh^2 M)\|W_r\|_\infty < 1$, the ESN restricted to $[-1, 1]^r$ satisfies the Echo
  State Property and exhibits uniform pullback convergence to a unique entire solution
  $\mathbf{x}_*$: $d_H(\Phi_{k-n}^n(\mathbf{u}, [-1, 1]^r), \{x_*[k]\}) \to 0$.
- **Erratum 1 (`erratum_diabolic_fixedPt_and_comp`)**: Section 2.3 (line 402) prints that $f_1$
  has fixed point $x = 2$ (in fact $f_1(2) = f(1) = 1 \ne 2$, while its true attractor is $-2$)
  and writes $f_0(f_1(x)) = f(f(x))$ (in fact $f_0(f_1(x)) = f(f(x - 1)) + 1$, differing at
  $x = 3$ where $f_0(f_1(3)) = 9/4 \ne 3/2 = f(f(3))$).
- **Erratum 2 (`erratum_thm_echoone_without_recurrence`)**: Theorem 2.4 (,
  line 378) omits the hypothesis $m_1^+ < \infty$ (that symbol $0$ recurs with bounded gaps);
  we construct an explicit $C^1$ two-mode switching system on $X = [-2, 2]$ satisfying
  Assumption 2.1 with $L(0) = 1$ and $L(1) = 2$ where the constant sequence $v[k] \equiv 1$
  belongs to $\mathcal{U}((m_{\min}, 1), (\infty, \infty))$ for every $m_{\min} \ge 2$ yet has
  echo index $\mathcal{I}(\mathbf{v}) \ge 2 \ne 1$.

## Main declarations

* `tendsto_asymHausdorffDist_esnMap_of_large_input`: Section 3.1 uniform Hausdorff attraction of
  $[-1, 1]^r$ under large-amplitude ESN input forcing.
* `erratum_diabolic_fixedPt_and_comp`: counterexample to the Section 2.3 fixed-point and
  composition typos.
* `erratum_thm_echoone_without_recurrence`: counterexample showing Theorem 2.4 requires finite
  upper repetition bounds $m_j^+ < \infty$ for $j \ne i_0$.

## Source correspondence

* `Transitions-in-echo-index.tex` (`arXiv:2309.04728`):
  - Section 2.2 (Theorem 2.4, , line 378):
    `erratum_thm_echoone_without_recurrence`.
  - Section 2.3 (line 402): `erratum_diabolic_fixedPt_and_comp`.
  - Section 3.1 (lines 461–478): `tendsto_asymHausdorffDist_esnMap_of_large_input`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped NNReal Matrix

namespace Papers.arxiv_2309_04728

open SymbolicDynamics.FullShift

/-! ### Section 3.1: Large-Input Forcing in Echo State Networks -/

section ESNLargeInputForcing

/-- **Section 3.1 (ESN large-input forcing)**: when $0 < \alpha \le 1$, $M \ge 0$,
$(1 - \tanh^2 M) \|W_r\|_\infty < 1$, and an entire input sequence $\mathbf{u} : \mathbb{Z} \to
\mathbb{R}^p$ satisfies $|(W_{\mathrm{in}} u[k])_i| \ge \|W_r\|_\infty + M$ for all $k, i$,
the ESN map restricted to $[-1, 1]^r$ exhibits uniform pullback convergence to a unique
entire solution $\mathbf{x}_*$ (`d_H(\Phi_{k-n}^n(\mathbf{u}, [-1, 1]^r), \{x_*[k]\}) \to 0`). -/
theorem tendsto_asymHausdorffDist_esnMap_of_large_input {r p : ℕ} [NeZero r]
    (W_r : Matrix (Fin r) (Fin r) ℝ) (W_in : Matrix (Fin r) (Fin p) ℝ)
    {α M : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M)
    (hcontr : (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r < 1)
    {u : ℤ → Fin p → ℝ}
    (hu : ∀ (k : ℤ) (i : Fin r), maxRowAbsSum W_r + M ≤ |(W_in *ᵥ u k) i|) :
    let fCube : esnHypercube r → (Fin p → ℝ) → esnHypercube r := fun x inp ↦
      ⟨esnMap W_r W_in α x.1 inp, esnMap_mem_esnHypercube W_r W_in hα0.le hα1 x.2 inp⟩
    ∃ x_star : ℤ → esnHypercube r,
      IsEntireSolution fCube u x_star ∧
      HasEchoStateProperty fCube u ∧
      ∀ k : ℤ, Tendsto
        (fun n : ℕ ↦ asymHausdorffDist
          (pullbackImage fCube (shift k u) n) ({x_star k} : Set (esnHypercube r)))
        atTop (nhds 0) := by
  intro fCube
  have htM : -1 ≤ Real.tanh M ∧ Real.tanh M ≤ 1 := abs_le.mp (abs_tanh_le_one M)
  have hsech : 0 ≤ 1 - Real.tanh M ^ 2 := by nlinarith [htM.1, htM.2]
  have hprod0 : 0 ≤ (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r :=
    mul_nonneg hsech (maxRowAbsSum_nonneg W_r)
  have hk_nonneg : 0 ≤ 1 - α * (1 - (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r) := by nlinarith
  have hk_lt_one : 1 - α * (1 - (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r) < 1 := by nlinarith
  let K : NNReal := ⟨1 - α * (1 - (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r), hk_nonneg⟩
  have hK_coe : (K : ℝ) = 1 - α * (1 - (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r) := rfl
  have hstep_lip : ∀ (inp : Fin p → ℝ),
      (∀ i : Fin r, maxRowAbsSum W_r + M ≤ |(W_in *ᵥ inp) i|) →
      ∀ (x y : esnHypercube r), dist (fCube x inp) (fCube y inp) ≤ (K : ℝ) * dist x y := by
    intro inp hinp x y
    rw [hK_coe, Subtype.dist_eq]
    refine (dist_pi_le_iff (mul_nonneg hk_nonneg dist_nonneg)).2 fun i ↦ ?_
    dsimp [fCube]
    rw [Real.dist_eq]
    have hcoord : (1 - α) * x.1 i + α * Real.tanh ((W_r *ᵥ x.1) i + (W_in *ᵥ inp) i) -
        ((1 - α) * y.1 i + α * Real.tanh ((W_r *ᵥ y.1) i + (W_in *ᵥ inp) i)) =
        (1 - α) * (x.1 i - y.1 i) +
          α * (Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ inp) i) -
            Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ inp) i)) := by
      simp only [Pi.add_apply]; ring
    rw [hcoord]
    have hxi : |(W_r *ᵥ x.1) i| ≤ maxRowAbsSum W_r := abs_mulVec_le_of_mem_esnHypercube W_r x.2 i
    have hyi : |(W_r *ᵥ y.1) i| ≤ maxRowAbsSum W_r := abs_mulVec_le_of_mem_esnHypercube W_r y.2 i
    have htanh_tail :
        |Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ inp) i) - Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ inp) i)| ≤
          (1 - Real.tanh M ^ 2) *
            |(W_r *ᵥ x.1 + W_in *ᵥ inp) i - (W_r *ᵥ y.1 + W_in *ᵥ inp) i| := by
      rcases le_abs.mp (hinp i) with hpos | hneg
      · refine abs_tanh_sub_tanh_le_of_lower_bound hM ?_ ?_
        · have := (abs_le.mp hxi).1; simp only [Pi.add_apply]; linarith
        · have := (abs_le.mp hyi).1; simp only [Pi.add_apply]; linarith
      · refine abs_tanh_sub_tanh_le_of_upper_bound hM ?_ ?_
        · have := (abs_le.mp hxi).2; simp only [Pi.add_apply]; linarith
        · have := (abs_le.mp hyi).2; simp only [Pi.add_apply]; linarith
    have htanh :
        |Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ inp) i) - Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ inp) i)| ≤
          (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r * dist x.1 y.1 := by
      calc
        |Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ inp) i) - Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ inp) i)|
          ≤ (1 - Real.tanh M ^ 2) *
              |(W_r *ᵥ x.1 + W_in *ᵥ inp) i - (W_r *ᵥ y.1 + W_in *ᵥ inp) i| := htanh_tail
        _ = (1 - Real.tanh M ^ 2) * |(W_r *ᵥ x.1 - W_r *ᵥ y.1) i| := by
          simp [sub_eq_add_neg, add_assoc]
        _ ≤ (1 - Real.tanh M ^ 2) * (maxRowAbsSum W_r * dist x.1 y.1) :=
          mul_le_mul_of_nonneg_left (abs_mulVec_sub_mulVec_le W_r x.1 y.1 i) hsech
        _ = (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r * dist x.1 y.1 := by ring
    have hxy : |x.1 i - y.1 i| ≤ dist x.1 y.1 := dist_le_pi_dist x.1 y.1 i
    calc
      |(1 - α) * (x.1 i - y.1 i) +
          α * (Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ inp) i) -
            Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ inp) i))|
        ≤ |(1 - α) * (x.1 i - y.1 i)| +
          |α * (Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ inp) i) -
            Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ inp) i))| := abs_add_le _ _
      _ = (1 - α) * |x.1 i - y.1 i| +
          α * |Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ inp) i) -
            Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ inp) i)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_pos hα0]
      _ ≤ (1 - α) * dist x.1 y.1 +
          α * ((1 - Real.tanh M ^ 2) * maxRowAbsSum W_r * dist x.1 y.1) := by gcongr
      _ = (1 - α * (1 - (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r)) * dist x y := by
        rw [Subtype.dist_eq]; ring
  have hcoc_lip : ∀ (n : ℕ) (k : ℤ) (x y : esnHypercube r),
      dist (cocycle fCube n (shift (k - (n : ℤ)) u) x)
        (cocycle fCube n (shift (k - (n : ℤ)) u) y) ≤ (K : ℝ) ^ n * dist x y := by
    intro n
    induction n with
    | zero => intro _ x y; simp
    | succ n ih =>
      intro k x y
      rw [cocycle_succ, cocycle_succ, pow_succ', mul_assoc]
      have hidx : (k - ((n + 1 : ℕ) : ℤ)) + (n : ℤ) = k - 1 := by push_cast; omega
      have hsh : shift (k - ((n + 1 : ℕ) : ℤ)) u (n : ℤ) = u (k - 1) := by
        rw [shift_apply, hidx]
      have hprev_idx : k - ((n + 1 : ℕ) : ℤ) = (k - 1) - (n : ℤ) := by push_cast; omega
      rw [hsh]
      calc
        dist (fCube (cocycle fCube n (shift (k - ((n + 1 : ℕ) : ℤ)) u) x) (u (k - 1)))
            (fCube (cocycle fCube n (shift (k - ((n + 1 : ℕ) : ℤ)) u) y) (u (k - 1)))
            ≤ (K : ℝ) * dist (cocycle fCube n (shift (k - ((n + 1 : ℕ) : ℤ)) u) x)
                (cocycle fCube n (shift (k - ((n + 1 : ℕ) : ℤ)) u) y) :=
              hstep_lip (u (k - 1)) (hu (k - 1)) _ _
        _ ≤ (K : ℝ) * ((K : ℝ) ^ n * dist x y) := by
              rw [hprev_idx]
              exact mul_le_mul_of_nonneg_left (ih (k - 1) x y) hk_nonneg
  have hdiam_le2 : ∀ x y : esnHypercube r, dist x y ≤ 2 := by
    intro x y
    rw [Subtype.dist_eq, dist_pi_le_iff (by norm_num)]
    intro i
    have hx := (mem_esnHypercube_iff.mp x.2) i
    have hy := (mem_esnHypercube_iff.mp y.2) i
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have h0_mem : (0 : Fin r → ℝ) ∈ esnHypercube r :=
    mem_esnHypercube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  have : Nonempty (esnHypercube r) := ⟨⟨0, h0_mem⟩⟩
  have : CompactSpace (esnHypercube r) := isCompact_iff_compactSpace.mp (isCompact_esnHypercube r)
  have hmul_cont : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin m),
      Continuous fun v : Fin n → ℝ ↦ (A *ᵥ v) j := by
    intro m n A j
    have heq : (fun v : Fin n → ℝ ↦ (A *ᵥ v) j) = fun v ↦ ∑ l : Fin n, A j l * v l := by
      ext v; rfl
    rw [heq]; fun_prop
  have htanh_cont : Continuous Real.tanh := by
    have heq : Real.tanh = fun x : ℝ ↦ 1 - 2 / (Real.exp (2 * x) + 1) :=
      funext tanh_eq_one_sub_two_div
    rw [heq]
    refine continuous_const.sub (continuous_const.div ?_ fun x ↦ by positivity)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const
  have hcont_f : Continuous (Function.uncurry fCube) := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ ?_
    simp only [esnMap_apply, Pi.add_apply]
    exact (continuous_const.mul ((continuous_pi_iff.mp continuous_subtype_val i).comp
      continuous_fst)).add (continuous_const.mul (htanh_cont.comp
        (((hmul_cont W_r i).comp (continuous_subtype_val.comp continuous_fst)).add
          ((hmul_cont W_in i).comp continuous_snd))))
  have hdiam_tend : Tendsto (fun n : ℕ ↦ (K : ℝ) ^ n * 2) atTop (nhds 0) := by
    simpa [hK_coe] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hk_nonneg hk_lt_one).mul_const (2 : ℝ)
  have hpk_nonempty : ∀ k : ℤ, (pullbackKernel fCube (shift k u)).Nonempty :=
    fun k ↦ nonempty_pullbackKernel hcont_f (shift k u)
  have hpk_sing : ∀ k : ℤ, ∃ z : esnHypercube r, pullbackKernel fCube (shift k u) = {z} := by
    intro k
    obtain ⟨z, hz⟩ := hpk_nonempty k
    refine ⟨z, Set.Subset.antisymm (fun w hw ↦ ?_) (Set.singleton_subset_iff.mpr hz)⟩
    rw [Set.mem_singleton_iff]
    refine dist_le_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hdiam_tend ?_)
    filter_upwards with n
    rw [pullbackKernel_def, Set.mem_iInter] at hz hw
    obtain ⟨yw, hyw⟩ := hw n
    obtain ⟨yz, hyz⟩ := hz n
    have hsh : shift (-(n : ℤ)) (shift k u) = shift (k - (n : ℤ)) u := by
      rw [← shift_add]; congr 1
    rw [hsh] at hyw hyz
    rw [← hyw, ← hyz]
    calc
      dist (cocycle fCube n (shift (k - (n : ℤ)) u) yw)
          (cocycle fCube n (shift (k - (n : ℤ)) u) yz)
          ≤ (K : ℝ) ^ n * dist yw yz := hcoc_lip n k yw yz
      _ ≤ (K : ℝ) ^ n * 2 := mul_le_mul_of_nonneg_left (hdiam_le2 yw yz) (pow_nonneg hk_nonneg n)
  choose x_star hx_star using hpk_sing
  have hesp : HasEchoStateProperty fCube u :=
    (hasEchoStateProperty_iff_forall_pullbackKernel_singleton hcont_f u).mpr fun k ↦
      ⟨x_star k, hx_star k⟩
  obtain ⟨x_star', hsol', _⟩ :=
    (hasEchoStateProperty_iff_existsUnique_entireSolution hcont_f u).mp hesp
  have hstar_eq : x_star = x_star' := by
    funext k
    have hmem : x_star' k ∈ pullbackKernel fCube (shift k u) :=
      (mem_pullbackKernel_iff_exists_entireSolution hcont_f).mpr
        ⟨shift k x_star', hsol'.shift k, by simp [shift_apply]⟩
    rw [hx_star k, Set.mem_singleton_iff] at hmem
    exact hmem.symm
  have hsol : IsEntireSolution fCube u x_star := hstar_eq ▸ hsol'
  refine ⟨x_star, hsol, hesp, fun k ↦ ?_⟩
  simp only [asymHausdorffDist_singleton]
  refine squeeze_zero (fun n ↦ pointPullbackDist_nonneg _ _) (fun n ↦ ?_) hdiam_tend
  refine pointPullbackDist_le (nonempty_pullbackImage fCube (shift k u) n) ?_
  rintro _ ⟨y, hy⟩
  have hsh : shift (-(n : ℤ)) (shift k u) = shift (k - (n : ℤ)) u := by
    rw [← shift_add]; congr 1
  rw [hsh] at hy
  rw [← hy]
  have hxk_eq : cocycle fCube n (shift (k - (n : ℤ)) u) (x_star (k - (n : ℤ))) = x_star k := by
    have h1 := (hsol.apply_add_nat (k - (n : ℤ)) n).symm
    have hidx : k - (n : ℤ) + (n : ℤ) = k := by ring
    rwa [hidx] at h1
  rw [← hxk_eq]
  calc
    dist (cocycle fCube n (shift (k - (n : ℤ)) u) y)
        (cocycle fCube n (shift (k - (n : ℤ)) u) (x_star (k - (n : ℤ))))
        ≤ (K : ℝ) ^ n * dist y (x_star (k - (n : ℤ))) := hcoc_lip n k y _
    _ ≤ (K : ℝ) ^ n * 2 :=
          mul_le_mul_of_nonneg_left (hdiam_le2 y _) (pow_nonneg hk_nonneg n)

end ESNLargeInputForcing

/-! ### Compiling Counterexamples for Source Discrepancies -/

section SourceErrata

/-- **Erratum 1 counterexample**: in Section 2.3 (line 402), the preprint prints that
$f_1(x) = f(x - 1)$ has a fixed point at $x = 2$ and writes $f_0(f_1(x)) = f(f(x))$.
In fact $f_1(2) = f(1) = 1 \ne 2$ (the unique attractor of $f_1$ is $x = -2$), and at $x = 3$
we have $f_0(f_1(3)) = 9/4 \ne 3/2 = f(f(3))$. -/
theorem erratum_diabolic_fixedPt_and_comp :
    diabolicF1 2 ≠ 2 ∧ diabolicF0 (diabolicF1 3) ≠ diabolicBase (diabolicBase 3) := by
  have hf1_2 : diabolicF1 2 = 1 := by
    rw [diabolicF1_apply, show (2 : ℝ) - 1 = 1 by ring, diabolicBase_of_one_le le_rfl]
    norm_num
  have hf1_3 : diabolicF1 3 = 3 / 2 := by
    rw [diabolicF1_apply, show (3 : ℝ) - 1 = 2 by ring, diabolicBase_of_one_le (by norm_num)]
    norm_num
  have hf0_f1_3 : diabolicF0 (diabolicF1 3) = 9 / 4 := by
    rw [hf1_3, diabolicF0_apply, diabolicBase_of_one_le (by norm_num)]
    norm_num
  have hff_3 : diabolicBase (diabolicBase 3) = 3 / 2 := by
    rw [diabolicBase_of_one_le (by norm_num : (1 : ℝ) ≤ 3),
      show (1 : ℝ) + (3 - 1) / 2 = 2 by norm_num, diabolicBase_of_one_le (by norm_num)]
    norm_num
  exact ⟨by rw [hf1_2]; norm_num, by rw [hf0_f1_3, hff_3]; norm_num⟩

/-- Contracting affine mode $f_0(x) = (x + 1)/2$ on $[-2, 2]$ for the Theorem 2.4 counterexample. -/
noncomputable def erratumMode0 (x : ℝ) : ℝ := (x + 1) / 2

/-- Bistable cubic mode $f_1(x) = \frac{5}{4}x - \frac{1}{4}x^3$ on $[-2, 2]$ with attractors
$\pm 1$ for the Theorem 2.4 counterexample. -/
noncomputable def erratumMode1 (x : ℝ) : ℝ := (5 / 4 : ℝ) * x - (1 / 4 : ℝ) * x ^ 3

/-- Two-mode switching system on $[-2, 2]$ with $L(0) = 1$ and $L(1) = 2$. -/
noncomputable def erratumModes : Fin 2 → ℝ → ℝ := fun i ↦ match i with
  | ⟨0, _⟩ => erratumMode0
  | ⟨1, _⟩ => erratumMode1

private lemma iterate_erratumMode0 (x : ℝ) (n : ℕ) :
    erratumMode0^[n] x - 1 = (1 / 2 : ℝ) ^ n * (x - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', erratumMode0, pow_succ']
    linarith

private lemma tendsto_iterate_erratumMode0 (x : ℝ) :
    Tendsto (fun n : ℕ ↦ erratumMode0^[n] x) atTop (nhds 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (x - 1) + 1) atTop (nhds (0 * (x - 1) + 1)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).add
      tendsto_const_nhds
  rw [zero_mul, zero_add] at hlim
  refine hlim.congr fun n ↦ ?_
  linarith [iterate_erratumMode0 x n]

private lemma erratumMode1_sub_one (x : ℝ) :
    erratumMode1 x - 1 = (x - 1) * (4 - x * (x + 1)) / 4 := by
  unfold erratumMode1; ring

private lemma erratumMode1_half_inv {x : ℝ} (hhalf : 1 / 2 ≤ x) (hx2 : x ≤ 2) :
    (1 / 2 : ℝ) ≤ erratumMode1 x ∧ erratumMode1 x ≤ 2 ∧
      |erratumMode1 x - 1| ≤ (13 / 16 : ℝ) * |x - 1| := by
  have hfactor : erratumMode1 x - 1 = ((4 - x * (x + 1)) / 4) * (x - 1) := by
    rw [erratumMode1_sub_one]; ring
  have hcoef : |(4 - x * (x + 1)) / 4| ≤ 13 / 16 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num), abs_le]
    constructor <;> nlinarith
  have hcontr : |erratumMode1 x - 1| ≤ (13 / 16 : ℝ) * |x - 1| := by
    rw [hfactor, abs_mul]
    exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  have hx1 : |x - 1| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have habs1 : |erratumMode1 x - 1| ≤ 13 / 16 := by nlinarith
  have hbnd := abs_le.mp habs1
  have hge_half : (1 / 2 : ℝ) ≤ erratumMode1 x := by
    have hpoly : erratumMode1 x - 1 / 2 = (2 - x) * (x ^ 2 + 2 * x - 1) / 4 := by
      unfold erratumMode1; ring
    have hpos_prod : 0 ≤ (2 - x) * (x ^ 2 + 2 * x - 1) := by nlinarith
    linarith
  exact ⟨hge_half,
    by linarith [show (1 : ℝ) + 13 / 16 ≤ 2 by norm_num, hbnd.2], hcontr⟩

private lemma erratumMode1_pos_lt_half {x : ℝ} (hx0 : 0 < x) (hhalf : x < 1 / 2) :
    (19 / 16 : ℝ) * x ≤ erratumMode1 x := by
  dsimp [erratumMode1]
  have hsq : x ^ 2 ≤ 1 / 4 := by nlinarith
  have h1 : (19 / 4 : ℝ) * x ≤ x * (5 - x ^ 2) := by nlinarith
  linarith [show (5 / 4 : ℝ) * x - (1 / 4 : ℝ) * x ^ 3 = x * (5 - x ^ 2) / 4 by ring]

private lemma erratumMode1_pos_range {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) :
    0 < erratumMode1 x ∧ erratumMode1 x ≤ 2 := by
  dsimp [erratumMode1]
  have hsq : x ^ 2 ≤ 4 := by nlinarith
  have h1 : 0 < x * (5 - x ^ 2) := mul_pos hx0 (by linarith)
  constructor
  · linarith [show (5 / 4 : ℝ) * x - (1 / 4 : ℝ) * x ^ 3 = x * (5 - x ^ 2) / 4 by ring]
  · nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]

private lemma tendsto_iterate_erratumMode1_half {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx2 : x ≤ 2) :
    Tendsto (fun n : ℕ ↦ erratumMode1^[n] x) atTop (nhds 1) := by
  have hinv : ∀ n : ℕ, (1 / 2 : ℝ) ≤ erratumMode1^[n] x ∧ erratumMode1^[n] x ≤ 2 ∧
      |erratumMode1^[n] x - 1| ≤ (13 / 16 : ℝ) ^ n * |x - 1| := by
    intro n
    induction n with
    | zero => exact ⟨hx0, hx2, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      obtain ⟨h1, h2, h3⟩ := erratumMode1_half_inv ih.1 ih.2.1
      refine ⟨h1, h2, le_trans h3 ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2.2 (by norm_num : (0 : ℝ) ≤ 13 / 16)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ ↦ (13 / 16 : ℝ) ^ n * |x - 1|)
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · simpa [Real.norm_eq_abs] using (hinv n).2.2
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 13 / 16) (by norm_num : (13 / 16 : ℝ) < 1)).mul_const |x - 1|

private lemma tendsto_iterate_erratumMode1_pos {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) :
    Tendsto (fun n : ℕ ↦ erratumMode1^[n] x) atTop (nhds 1) := by
  have hrange : ∀ n : ℕ, 0 < erratumMode1^[n] x ∧ erratumMode1^[n] x ≤ 2 := by
    intro n
    induction n with
    | zero => exact ⟨hx0, hx2⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact erratumMode1_pos_range ih.1 ih.2
  have hex_half : ∃ N : ℕ, (1 / 2 : ℝ) ≤ erratumMode1^[N] x := by
    by_contra hall
    push Not at hall
    have hgrow : ∀ n : ℕ, (19 / 16 : ℝ) ^ n * x ≤ erratumMode1^[n] x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        have hlt := erratumMode1_pos_lt_half (hrange n).1 (hall n)
        have hmul : (19 / 16 : ℝ) * ((19 / 16 : ℝ) ^ n * x) ≤
            (19 / 16 : ℝ) * erratumMode1^[n] x :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        linarith
    have hlim : Tendsto (fun n : ℕ ↦ (19 / 16 : ℝ) ^ n * x) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 19 / 16)).atTop_mul_const hx0
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Filter.eventually_ge_atTop 1))
    linarith [hN N le_rfl, hgrow N, hall N]
  obtain ⟨N, hN⟩ := hex_half
  rw [← tendsto_add_atTop_iff_nat N]
  have htail := tendsto_iterate_erratumMode1_half hN (hrange N).2
  refine htail.congr fun n ↦ ?_
  rw [Function.iterate_add_apply]

private lemma erratumMode1_neg_eq (x : ℝ) :
    erratumMode1 (-x) = -erratumMode1 x := by
  dsimp [erratumMode1]; ring

private lemma iterate_erratumMode1_neg (x : ℝ) (n : ℕ) :
    erratumMode1^[n] (-x) = -(erratumMode1^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, erratumMode1_neg_eq]

private lemma tendsto_iterate_erratumMode1_neg {x : ℝ} (hx2 : -2 ≤ x) (hx0 : x < 0) :
    Tendsto (fun n : ℕ ↦ erratumMode1^[n] x) atTop (nhds (-1)) := by
  have hpos := tendsto_iterate_erratumMode1_pos (neg_pos.mpr hx0) (by linarith)
  have hneg := hpos.neg
  refine hneg.congr fun n ↦ ?_
  have h1 := iterate_erratumMode1_neg (-x) n
  rw [neg_neg] at h1
  linarith

private lemma isUnit_toSpanSingleton_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    IsUnit (ContinuousLinearMap.toSpanSingleton ℝ a) :=
  ⟨⟨ContinuousLinearMap.toSpanSingleton ℝ a, ContinuousLinearMap.toSpanSingleton ℝ a⁻¹,
    ContinuousLinearMap.ext fun x ↦ by simp [mul_assoc, inv_mul_cancel₀ ha],
    ContinuousLinearMap.ext fun x ↦ by simp [mul_assoc, mul_inv_cancel₀ ha]⟩, rfl⟩

/-- **Erratum 2 counterexample**: in Theorem 2.4 (, line 378), the paper
states $\mathcal{I}(\mathbf{v}) = 1$ for two-symbol min-max input sequences $\mathbf{v}$ when
mode $0$ has a single attractor ($L(0) = 1$) and $m_i^- \ge m_{\min}$ for $i \in \{0, 1\}$,
omitting the condition $m_1^+ < \infty$ (that symbol $0$ recurs with bounded gaps). Here we
construct a $C^1$ switching system on $X = [-2, 2]$ satisfying Assumption 2.1 with $L(0) = 1$
and $L(1) = 2$ such that the constant sequence $v[k] \equiv 1$ belongs to
$\mathcal{U}((m_{\min}, 1), (\top, \top))$ for every $m_{\min} \ge 2$, yet
$\mathcal{I}(\mathbf{v}) \ge 2 \ne 1$. -/
theorem erratum_thm_echoone_without_recurrence :
    ∃ (X : Set ℝ) (h : AssumptionUASPS volume X erratumModes),
      h.numAttractors 0 = 1 ∧
      h.numAttractors 1 = 2 ∧
      let v : ℤ → Fin 2 := fun _ ↦ 1
      (∀ m_min : ℕ, v ∈ runLengthSubshift ![m_min, 1] ![⊤, ⊤]) ∧
      ∀ {μX : Measure X} [Measure.IsOpenPosMeasure μX],
        echoIndex h.domainMap μX v ≠ 1 := by
  let X : Set ℝ := Set.Icc (-2 : ℝ) 2
  have hmaps : ∀ i : Fin 2, MapsTo (erratumModes i) X X := by
    intro i x hx
    fin_cases i
    · change erratumMode0 x ∈ Set.Icc (-2 : ℝ) 2
      dsimp [erratumMode0]
      constructor <;> linarith [hx.1, hx.2]
    · change erratumMode1 x ∈ Set.Icc (-2 : ℝ) 2
      rcases lt_trichotomy x 0 with hneg | rfl | hpos
      · have h1 := erratumMode1_pos_range (neg_pos.mpr hneg) (by linarith [hx.1])
        have heq := erratumMode1_neg_eq (-x)
        rw [neg_neg] at heq
        constructor <;> linarith [h1.1, h1.2]
      · dsimp [erratumMode1]; constructor <;> norm_num
      · have h1 := erratumMode1_pos_range hpos hx.2
        constructor <;> linarith [h1.1.le, h1.2]
  have hcd : ∀ i : Fin 2, ContDiff ℝ 1 (erratumModes i) := by
    intro i
    fin_cases i
    · change ContDiff ℝ 1 erratumMode0
      unfold erratumMode0
      fun_prop
    · change ContDiff ℝ 1 erratumMode1
      unfold erratumMode1
      fun_prop
  have hae : ∀ i : Fin 2, ∀ᵐ x ∂(volume.restrict X), IsUnit (fderiv ℝ (erratumModes i) x) := by
    intro i
    fin_cases i
    · refine Eventually.of_forall fun x ↦ ?_
      change IsUnit (fderiv ℝ erratumMode0 x)
      have hd : HasDerivAt erratumMode0 (1 / 2 : ℝ) x := by
        unfold erratumMode0
        simpa using ((hasDerivAt_id x).add_const 1).div_const 2
      rw [hd.hasFDerivAt.fderiv]
      exact isUnit_toSpanSingleton_of_ne_zero (by norm_num)
    · have hzero_finite : ({x : ℝ | (5 / 4 : ℝ) - (3 / 4 : ℝ) * x ^ 2 = 0} : Set ℝ).Finite := by
        have hsub : {x : ℝ | (5 / 4 : ℝ) - (3 / 4 : ℝ) * x ^ 2 = 0} ⊆
            {Real.sqrt (5 / 3), -Real.sqrt (5 / 3)} := by
          intro x hx
          simp only [Set.mem_ofPred_eq] at hx
          have hsq : x ^ 2 = Real.sqrt (5 / 3) ^ 2 := by
            rw [Real.sq_sqrt (by norm_num)]
            linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
        exact ((Set.finite_singleton _).insert _).subset hsub
      have hnull : volume {x : ℝ | (5 / 4 : ℝ) - (3 / 4 : ℝ) * x ^ 2 = 0} = 0 :=
        hzero_finite.measure_zero volume
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hnull
      change ¬IsUnit (fderiv ℝ erratumMode1 x) at hx
      change (5 / 4 : ℝ) - (3 / 4 : ℝ) * x ^ 2 = 0
      by_contra hne
      apply hx
      have hd : HasDerivAt erratumMode1 ((5 / 4 : ℝ) - (3 / 4 : ℝ) * x ^ 2) x := by
        unfold erratumMode1
        have h1 : HasDerivAt (fun y : ℝ ↦ (5 / 4 : ℝ) * y) (5 / 4 : ℝ) x := by
          simpa using (hasDerivAt_id x).const_mul (5 / 4 : ℝ)
        have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℝ) * y ^ 3) ((3 / 4 : ℝ) * x ^ 2) x := by
          have hp := ((hasDerivAt_id x).mul
            ((hasDerivAt_id x).mul (hasDerivAt_id x))).const_mul (1 / 4 : ℝ)
          convert hp using 1
          · ext y; simp only [id_eq, Pi.mul_apply]; ring
          · simp only [id_eq, Pi.mul_apply]; ring
        exact h1.sub h2
      rw [hd.hasFDerivAt.fderiv]
      exact isUnit_toSpanSingleton_of_ne_zero hne
  have hhyp0 : IsHyperbolicAttractorAt erratumMode0 1 := by
    refine ⟨by dsimp [erratumMode0]; norm_num, ?_, 1, le_rfl, ?_⟩
    · unfold erratumMode0; fun_prop
    · have hd : HasDerivAt erratumMode0 (1 / 2 : ℝ) 1 := by
        unfold erratumMode0
        simpa using ((hasDerivAt_id (1 : ℝ)).add_const 1).div_const 2
      rw [hd.hasFDerivAt.fderiv, pow_one]
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simp [Real.norm_eq_abs]
      linarith [abs_nonneg y]
  have hhyp1_pos : IsHyperbolicAttractorAt erratumMode1 1 := by
    refine ⟨by dsimp [erratumMode1]; norm_num, ?_, 1, le_rfl, ?_⟩
    · unfold erratumMode1; fun_prop
    · have hd : HasDerivAt erratumMode1 (1 / 2 : ℝ) 1 := by
        unfold erratumMode1
        have h1 : HasDerivAt (fun y : ℝ ↦ (5 / 4 : ℝ) * y) (5 / 4 : ℝ) 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).const_mul (5 / 4 : ℝ)
        have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℝ) * y ^ 3) (3 / 4 : ℝ) 1 := by
          have hp := ((hasDerivAt_id (1 : ℝ)).mul
            ((hasDerivAt_id (1 : ℝ)).mul (hasDerivAt_id (1 : ℝ)))).const_mul (1 / 4 : ℝ)
          convert hp using 1
          · ext y; simp only [id_eq, Pi.mul_apply]; ring
          · simp only [id_eq, Pi.mul_apply]; norm_num
        convert h1.sub h2 using 1; norm_num
      rw [hd.hasFDerivAt.fderiv, pow_one]
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simp [Real.norm_eq_abs]
      linarith [abs_nonneg y]
  have hhyp1_neg : IsHyperbolicAttractorAt erratumMode1 (-1) := by
    refine ⟨by dsimp [erratumMode1]; norm_num, ?_, 1, le_rfl, ?_⟩
    · unfold erratumMode1; fun_prop
    · have hd : HasDerivAt erratumMode1 (1 / 2 : ℝ) (-1) := by
        unfold erratumMode1
        have h1 : HasDerivAt (fun y : ℝ ↦ (5 / 4 : ℝ) * y) (5 / 4 : ℝ) (-1) := by
          simpa using (hasDerivAt_id (-1 : ℝ)).const_mul (5 / 4 : ℝ)
        have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℝ) * y ^ 3) (3 / 4 : ℝ) (-1) := by
          have hp := ((hasDerivAt_id (-1 : ℝ)).mul
            ((hasDerivAt_id (-1 : ℝ)).mul (hasDerivAt_id (-1 : ℝ)))).const_mul (1 / 4 : ℝ)
          convert hp using 1
          · ext y; simp only [id_eq, Pi.mul_apply]; ring
          · simp only [id_eq, Pi.mul_apply]; norm_num
        convert h1.sub h2 using 1; norm_num
      rw [hd.hasFDerivAt.fderiv, pow_one]
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simp [Real.norm_eq_abs]
      linarith [abs_nonneg y]
  let h : AssumptionUASPS volume X erratumModes := {
    isCompact_domain := isCompact_Icc
    nonempty_domain := ⟨0, by norm_num, by norm_num⟩
    mapsTo_domain := hmaps
    contDiff := hcd
    ae_invertibleDeriv := hae
    numAttractors := fun i ↦ match i with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 2
    one_le_numAttractors := fun i ↦ by fin_cases i <;> decide
    attractor := fun i ↦ match i with
      | ⟨0, _⟩ => fun _ ↦ 1
      | ⟨1, _⟩ => fun j ↦ if j = 0 then 1 else -1
    attractor_mem := fun i j ↦ by
      fin_cases i
      · dsimp only at j
        simp [X]
        norm_num
      · fin_cases j <;> simp [X] <;> norm_num
    attractor_inj := fun i j₁ j₂ heq ↦ by
      fin_cases i
      · exact Subsingleton.elim j₁ j₂
      · fin_cases j₁ <;> fin_cases j₂ <;> simp at heq ⊢ <;> norm_num at heq
    hyperbolic := fun i j ↦ by
      fin_cases i
      · exact hhyp0
      · fin_cases j
        · exact hhyp1_pos
        · exact hhyp1_neg
    basin_ae_cover := fun i ↦ by
      fin_cases i
      · have hemp : X \ ⋃ j : Fin 1, attractorBasin (erratumModes ⟨0, by decide⟩) 1 = ∅ := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_iUnion, mem_attractorBasin_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro _ hex
          exact hex ⟨⟨0, by decide⟩, tendsto_iterate_erratumMode0 x⟩
        rw [hemp, measure_empty]
      · have hsub : X \ ⋃ j : Fin 2,
            attractorBasin (erratumModes ⟨1, by decide⟩) (if j = 0 then 1 else -1) ⊆ {0} := by
          intro x hx
          simp only [Set.mem_sdiff, Set.mem_iUnion, mem_attractorBasin_iff, not_exists] at hx
          rw [Set.mem_singleton_iff]
          rcases lt_trichotomy x 0 with hneg | rfl | hpos
          · exfalso
            have h1 := hx.2 ⟨1, by decide⟩
            exact h1 (tendsto_iterate_erratumMode1_neg hx.1.1 hneg)
          · rfl
          · exfalso
            have h1 := hx.2 ⟨0, by decide⟩
            exact h1 (tendsto_iterate_erratumMode1_pos hpos hx.1.2)
        exact measure_mono_null hsub (measure_singleton 0)
    transitionIdx := fun i k j ↦ match k with
      | ⟨0, _⟩ => ⟨0, by dsimp only; decide⟩
      | ⟨1, _⟩ => ⟨(j : ℕ), by
          have hj := j.isLt
          dsimp only at hj ⊢
          fin_cases i <;> dsimp only at hj <;> omega⟩
    attractor_mem_basin := fun i k j ↦ by
      fin_cases i <;> fin_cases k
      · exact tendsto_iterate_erratumMode0 1
      · fin_cases j; dsimp only; exact tendsto_iterate_erratumMode1_pos zero_lt_one (by norm_num)
      · fin_cases j
        · dsimp only; exact tendsto_iterate_erratumMode0 1
        · dsimp only; exact tendsto_iterate_erratumMode0 (-1)
      · fin_cases j
        · dsimp only; exact tendsto_iterate_erratumMode1_pos zero_lt_one (by norm_num)
        · change (-1 : ℝ) ∈ attractorBasin (erratumModes ⟨1, by decide⟩) (-1)
          exact @tendsto_iterate_erratumMode1_neg (-1) (by norm_num) (by norm_num)
  }
  let v : ℤ → Fin 2 := fun _ ↦ 1
  have hv_mem : ∀ m_min : ℕ, v ∈ runLengthSubshift ![m_min, 1] ![⊤, ⊤] := by
    intro m_min a b hab hforb
    rw [mem_runLengthForbiddenSet_iff] at hforb
    rcases hforb with ⟨i, hleft | hright⟩
    · rcases hleft with ⟨m, xL, xR, hm1, _, hxL, _, hword⟩
      have hlen := congrArg List.length hword
      simp only [wordSlice_def, hab, ↓reduceIte, List.length_ofFn, List.length_cons,
        List.length_append, List.length_replicate, List.length_nil] at hlen
      fin_cases i
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have h1_idx := congrArg (fun l : List (Fin 2) ↦ l[1]?) hword
        simp only [wordSlice_def, hab, ↓reduceIte, List.getElem?_ofFn, hlen,
          List.replicate_succ, List.cons_append, List.getElem?_cons_succ] at h1_idx
        exact absurd (Option.some.inj h1_idx) (by decide)
      · have h0 := congrArg (fun l : List (Fin 2) ↦ l[0]?) hword
        simp only [wordSlice_def, hab, ↓reduceIte, List.getElem?_ofFn, hlen,
          List.cons_append] at h0
        exact hxL (Option.some.inj h0).symm
    · fin_cases i <;> simp at hright
  have hx_uaes : ∀ (s : ℝ) (hs : s = 1 ∨ s = -1),
      IsUAES h.domainMap v (fun _ : ℤ ↦ (⟨s, by
        rcases hs with rfl | rfl <;> simp [X] <;> norm_num⟩ : X)) := by
    intro s hs
    have hfix1 : erratumMode1 s = s := by
      rcases hs with rfl | rfl <;> dsimp [erratumMode1] <;> norm_num
    have hcoc_eq : ∀ (m : ℕ) (k : ℤ) (y : X),
        (cocycle h.domainMap m (shift (k - (m : ℤ)) v) y).1 = erratumMode1^[m] y.1 := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro k y
        rw [cocycle_succ, Function.iterate_succ_apply']
        have hshift : k - ((m + 1 : ℕ) : ℤ) = (k - 1) - (m : ℤ) := by omega
        dsimp only [v, erratumModes]
        rw [hshift]
        exact congrArg erratumMode1 (ih (k - 1) y)
    have hiter_pos_bound : ∀ (m : ℕ) (z : ℝ), 1 / 2 ≤ z → z ≤ 2 →
        1 / 2 ≤ erratumMode1^[m] z ∧ erratumMode1^[m] z ≤ 2 ∧
          |erratumMode1^[m] z - 1| ≤ (13 / 16 : ℝ) ^ m * |z - 1| := by
      intro m
      induction m with
      | zero => intro z hz0 hz2; exact ⟨hz0, hz2, by simp⟩
      | succ m ih =>
        intro z hz0 hz2
        obtain ⟨h1, h2, h3⟩ := ih z hz0 hz2
        rw [Function.iterate_succ_apply', pow_succ']
        obtain ⟨h1', h2', h3'⟩ := erratumMode1_half_inv h1 h2
        refine ⟨h1', h2', le_trans h3' ?_⟩
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 13 / 16)
    refine ⟨fun k ↦ by ext; simpa [erratumModes, v] using hfix1.symm, 1 / 2, by norm_num,
      fun δ hδ ↦ ?_⟩
    have htend : Tendsto (fun n : ℕ ↦ (13 / 16 : ℝ) ^ n * (1 / 2 : ℝ)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
        (1 / 2 : ℝ)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend δ hδ
    refine ⟨N, fun k n hn y hy ↦ ?_⟩
    have hy_sub : |y.1 - s| ≤ 1 / 2 := by
      have h1 : dist y.1 s < 1 / 2 := Metric.mem_ball.mp hy
      rw [Real.dist_eq] at h1
      exact h1.le
    have hiter_sub : |erratumMode1^[n] y.1 - s| ≤ (13 / 16 : ℝ) ^ n * |y.1 - s| := by
      rcases hs with rfl | rfl
      · have hy0 : 1 / 2 ≤ y.1 := by linarith [(abs_le.mp hy_sub).1]
        exact (hiter_pos_bound n y.1 hy0 y.2.2).2.2
      · have hy0 : 1 / 2 ≤ -y.1 := by linarith [(abs_le.mp hy_sub).2]
        have hpos_bound := (hiter_pos_bound n (-y.1) hy0 (by linarith [y.2.1])).2.2
        rw [iterate_erratumMode1_neg] at hpos_bound
        have heq1 : |-(erratumMode1^[n] y.1) - 1| = |erratumMode1^[n] y.1 - (-1)| := by
          rw [← abs_neg]; congr 1; ring
        have heq2 : |-y.1 - 1| = |y.1 - (-1)| := by
          rw [← abs_neg]; congr 1; ring
        rwa [heq1, heq2] at hpos_bound
    have hN_n := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_n
    rw [Subtype.dist_eq, hcoc_eq n k y, Real.dist_eq]
    calc
      |erratumMode1^[n] y.1 - s| ≤ (13 / 16 : ℝ) ^ n * |y.1 - s| := hiter_sub
      _ ≤ (13 / 16 : ℝ) ^ n * (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hy_sub (pow_nonneg (by norm_num) n)
      _ < δ := hN_n
  let xsPair : Fin 2 → ℤ → X := fun e _ ↦
    if e = 0 then ⟨1, by simp [X]; norm_num⟩ else ⟨-1, by simp [X]; norm_num⟩
  have hinj : Function.Injective xsPair := by
    intro e₁ e₂ heq
    have h0 := congrArg Subtype.val (congrFun heq 0)
    fin_cases e₁ <;> fin_cases e₂ <;> simp [xsPair] at h0 ⊢ <;> norm_num at h0
  refine ⟨X, h, rfl, rfl, hv_mem, fun {μX} _ h1 ↦ ?_⟩
  have h2_le := le_echoIndex_of_card_uaes (μ := μX) hinj fun e ↦ by
    fin_cases e
    · simpa [xsPair] using hx_uaes 1 (Or.inl rfl)
    · simpa [xsPair] using hx_uaes (-1) (Or.inr rfl)
  rw [h1] at h2_le
  exact absurd (WithTop.coe_le_coe.mp h2_le) (by decide)

end SourceErrata

end Papers.arxiv_2309_04728

end
