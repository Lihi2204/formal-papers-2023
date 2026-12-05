module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Devroye, A. Mulgund, R. Shekhar, Gy.
   Turán, M. Žefran, Y. Zhou, "Interpreting Training Aspects of Deep-Learned Error-Correcting
   Codes", arXiv:2305.04347 (v1), https://arxiv.org/abs/2305.04347. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.PrefixBucket

/-!
# Analytic Power Constraint, Optimal Centering, Algorithm 3 Disproof and Repair, and Parity Init

Formalization of the non-recursive sliding-window automata / turbo encoder model, exact analytic
evaluation of average code power and mean from the constituent lookup table, optimal centering
constant minimizing the positive rescaling factor, disproof of the un-square-rooted rescaling
step in printed Algorithm 3 together with its exact square-root repair, block-length power drift
between short training length and long decoding length, and zero-mean unit-power initialization
from signed Walsh parities with active current-bit influence.

## Main declarations

- `slidingWindow`, `interleaveBits`, `interleaveBitsEquiv`, `cubeExpect_interleaveBits`,
  `turboStreamOut`, `cubeExpect_comp_turboStreamOut`: causal zero-padded length-$w$ sliding
  window, interleaver action on $\mathrm{Fin}\,k \to \mathrm{Bool}$, uniform expectation
  invariance, and multi-stream non-recursive turbo encoder output.
- `rate_div_blockLength_eq_inv`, `codeAvgPower`, `codeAvgPower_indep_interleaver`,
  `boundaryPadWindow`, `powFromTable`, `codeAvgPower_eq_boundary_add_main`,
  `codeAvgPower_eq_powFromTable`: average code power, interleaver invariance, and exact table
  decomposition into $w - 1$ zero-padded boundary terms and $k - w + 1$ interior terms.
- `codeMean`, `meanFromTable`, `codeMean_indep_interleaver`, `codeMean_eq_meanFromTable`,
  `codeAvgPower_sub_const`, `codeAvgPower_sub_const_eq_sq_add`, `codeAvgPower_sub_codeMean_le`,
  `codeAvgPower_sub_eq_min_iff`: average code mean, table evaluation, quadratic shift identity,
  and unique global optimality of centering at `codeMean` / `meanFromTable`.
- `constrainPowerPrinted`, `codeAvgPower_constrainPowerPrinted_eq_inv`,
  `codeAvgPower_constrainPowerPrinted_eq_one_iff`, `erratumTurboGen`,
  `constrainPowerPrinted_counterexample`, `constrainPowerRepaired`,
  `powFromTable_centered_pos_iff`, `constrainPowerRepaired_spec`,
  `constrainPowerRepaired_min_scale`: printed Algorithm 3, proof that its output has power
  $1 / S$, concrete rate-$1/3$ window-$5$ counterexample at $k = 16$ and $k = 100$, and repaired
  square-root normalization with unique minimum scale.
- `blockLengthDriftGen`, `blockLength_renormalization_needed`,
  `coordInf_signedWalshParity_ne_zero_iff`, `parity_init_zero_mean_unit_power`,
  `parity_without_last_bit_unit_mean_at_zero`: block-length power drift across $k = 16 \to 100$
  explaining re-normalization before decoder training, and exact zero-mean unit-power guarantees
  for active-current-bit Walsh parity initialization.

## Source correspondence

- `ISIT2023-arxiv.tex` (`arXiv:2305.04347v1`):
  - Section V-B1, lines 788–805: `slidingWindow`, `interleaveBits`, `turboStreamOut`,
    `codeAvgPower`.
  - Appendix G `\label{alg:alt_train}` (Algorithm 2, lines 1524–1554, specifically line 1540):
    `blockLengthDriftGen`, `blockLength_renormalization_needed`.
  - Appendix H, lines 1556–1606, Equation `\eqref{eq:pow_from_table}` (lines 1575–1578),
    Equation `\eqref{eq:opt_center}` (lines 1590–1592), and `\label{alg:power_constraint}`
    (Algorithm 3, lines 1595–1606): `rate_div_blockLength_eq_inv`,
    `codeAvgPower_indep_interleaver`, `boundaryPadWindow`, `powFromTable`,
    `codeAvgPower_eq_boundary_add_main`, `codeAvgPower_eq_powFromTable`, `codeMean`,
    `meanFromTable`, `codeMean_eq_meanFromTable`, `codeAvgPower_sub_const`,
    `codeAvgPower_sub_const_eq_sq_add`, `codeAvgPower_sub_codeMean_le`,
    `codeAvgPower_sub_eq_min_iff`, `constrainPowerPrinted`,
    `codeAvgPower_constrainPowerPrinted_eq_inv`, `constrainPowerPrinted_counterexample`,
    `constrainPowerRepaired`, `powFromTable_centered_pos_iff`, `constrainPowerRepaired_spec`,
    `constrainPowerRepaired_min_scale`.
  - Appendix I, lines 1608–1610: `coordInf_signedWalshParity_ne_zero_iff`,
    `parity_init_zero_mean_unit_power`, `parity_without_last_bit_unit_mean_at_zero`.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_04347

open scoped BigOperators BooleanFunction
open BooleanFunction

/-! ### Non-Recursive Sliding-Window Automata and Turbo Code Model -/

/-- Causal zero-padded length-$w$ sliding window extracted from a length-$k$ input bit block $u$
at position $i$, padding indices prior to the start of the block with `false`. -/
def slidingWindow (w k : ℕ) (u : Fin k → Bool) (i : Fin k) : Fin w → Bool :=
  fun t ↦ if h : w ≤ i.val + t.val + 1 then u ⟨i.val + t.val + 1 - w, by omega⟩ else false

lemma slidingWindow_def (w k : ℕ) (u : Fin k → Bool) (i : Fin k) :
    slidingWindow w k u i =
      fun t ↦ if h : w ≤ i.val + t.val + 1 then u ⟨i.val + t.val + 1 - w, by omega⟩ else false :=
  by rfl

@[simp]
lemma slidingWindow_apply (w k : ℕ) (u : Fin k → Bool) (i : Fin k) (t : Fin w) :
    slidingWindow w k u i t =
      if h : w ≤ i.val + t.val + 1 then u ⟨i.val + t.val + 1 - w, by omega⟩ else false :=
  by rfl

/-- Active-index evaluation of `slidingWindow` when $w \le i + t + 1$. -/
lemma slidingWindow_of_ge {w k : ℕ} (u : Fin k → Bool) (i : Fin k) (t : Fin w)
    (h : w ≤ i.val + t.val + 1) :
    slidingWindow w k u i t = u ⟨i.val + t.val + 1 - w, by omega⟩ := by
  simp [h]

/-- Boundary zero-padding evaluation of `slidingWindow` when $i + t + 1 < w$. -/
lemma slidingWindow_of_lt {w k : ℕ} (u : Fin k → Bool) (i : Fin k) (t : Fin w)
    (h : i.val + t.val + 1 < w) :
    slidingWindow w k u i t = false := by
  have hnot : ¬ w ≤ i.val + t.val + 1 := Nat.not_le.mpr h
  simp [hnot]

/-- Interior window formula: once $w \le i + 1$, no coordinates of `slidingWindow` are
zero-padded. -/
theorem slidingWindow_interior {w k : ℕ} (u : Fin k → Bool) {i : Fin k} (hi : w ≤ i.val + 1)
    (t : Fin w) :
    slidingWindow w k u i t = u ⟨i.val + t.val + 1 - w, by omega⟩ :=
  slidingWindow_of_ge u i t (by omega)

/-- The final coordinate $w - 1$ of `slidingWindow` is always the current input bit $u_i$. -/
theorem slidingWindow_last {w k : ℕ} (hw : 0 < w) (u : Fin k → Bool) (i : Fin k) :
    slidingWindow w k u i ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩ = u i := by
  have hge : w ≤ i.val + (w - 1) + 1 := by omega
  rw [slidingWindow_of_ge u i ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩ hge]
  exact congrArg u (Fin.ext (by dsimp; omega))

/-- Coordinate permutation of a length-$k$ bit string induced by an interleaver
$\pi \in \mathrm{Perm}(\mathrm{Fin}\,k)$. -/
def interleaveBits {k : ℕ} (π : Equiv.Perm (Fin k)) (u : Fin k → Bool) : Fin k → Bool :=
  fun i ↦ u (π i)

lemma interleaveBits_def {k : ℕ} (π : Equiv.Perm (Fin k)) (u : Fin k → Bool) :
    interleaveBits π u = fun i ↦ u (π i) :=
  by rfl

@[simp]
lemma interleaveBits_apply {k : ℕ} (π : Equiv.Perm (Fin k)) (u : Fin k → Bool) (i : Fin k) :
    interleaveBits π u i = u (π i) :=
  by rfl

/-- Bijection on the Boolean hypercube $\mathrm{Fin}\,k \to \mathrm{Bool}$ induced by an
interleaver $\pi$. -/
def interleaveBitsEquiv {k : ℕ} (π : Equiv.Perm (Fin k)) :
    (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun := interleaveBits π
  invFun := interleaveBits π.symm
  left_inv u := by ext i; simp
  right_inv u := by ext i; simp

@[simp]
lemma interleaveBitsEquiv_apply {k : ℕ} (π : Equiv.Perm (Fin k)) (u : Fin k → Bool) :
    interleaveBitsEquiv π u = interleaveBits π u :=
  by rfl

@[simp]
lemma interleaveBitsEquiv_symm_apply {k : ℕ} (π : Equiv.Perm (Fin k)) (u : Fin k → Bool) :
    (interleaveBitsEquiv π).symm u = interleaveBits π.symm u :=
  by rfl

/-- Uniform hypercube expectation is invariant under bit interleaving. -/
theorem cubeExpect_interleaveBits {k : ℕ} (π : Equiv.Perm (Fin k)) (φ : (Fin k → Bool) → ℝ) :
    cubeExpect (fun u ↦ φ (interleaveBits π u)) = cubeExpect φ :=
  cubeExpect_comp_equiv (interleaveBitsEquiv π) φ

/-- Output of stream $s \in \mathrm{Fin}\,m$ at time $i \in \mathrm{Fin}\,k$ for a non-recursive
rate-$1/m$ sliding-window turbo encoder with constituent lookup table $h$ and interleaver $\pi$:
streams $0, \dots, m - 2$ act on $u$ directly and stream $m - 1$ acts on the interleaved input. -/
def turboStreamOut (w k m : ℕ) (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ)
    (s : Fin m) (u : Fin k → Bool) (i : Fin k) : ℝ :=
  if s.val + 1 < m then h s (slidingWindow w k u i)
  else h s (slidingWindow w k (interleaveBits π u) i)

lemma turboStreamOut_def (w k m : ℕ) (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ)
    (s : Fin m) (u : Fin k → Bool) (i : Fin k) :
    turboStreamOut w k m π h s u i =
      if s.val + 1 < m then h s (slidingWindow w k u i)
      else h s (slidingWindow w k (interleaveBits π u) i) :=
  by rfl

@[simp]
lemma turboStreamOut_apply (w k m : ℕ) (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ)
    (s : Fin m) (u : Fin k → Bool) (i : Fin k) :
    turboStreamOut w k m π h s u i =
      if s.val + 1 < m then h s (slidingWindow w k u i)
      else h s (slidingWindow w k (interleaveBits π u) i) :=
  by rfl

/-- For every observable $\Phi : \mathbb{R} \to \mathbb{R}$, the uniform expectation of
$\Phi(\text{turboStreamOut})$ at stream $s$ and bit $i$ agrees with the un-interleaved sliding
window expectation. -/
theorem cubeExpect_comp_turboStreamOut (Φ : ℝ → ℝ) (w k m : ℕ) (π : Equiv.Perm (Fin k))
    (h : Fin m → (Fin w → Bool) → ℝ) (s : Fin m) (i : Fin k) :
    cubeExpect (fun u ↦ Φ (turboStreamOut w k m π h s u i)) =
      cubeExpect (fun u ↦ Φ (h s (slidingWindow w k u i))) := by
  by_cases hs : s.val + 1 < m
  · simp [hs]
  · simp only [turboStreamOut_apply, hs, ↓reduceIte]
    exact cubeExpect_interleaveBits π (fun v ↦ Φ (h s (slidingWindow w k v i)))

/-- Uniform expectation of `turboStreamOut` at stream $s$ and bit $i$ equals the un-interleaved
sliding window expectation. -/
theorem cubeExpect_turboStreamOut (w k m : ℕ) (π : Equiv.Perm (Fin k))
    (h : Fin m → (Fin w → Bool) → ℝ) (s : Fin m) (i : Fin k) :
    cubeExpect (fun u ↦ turboStreamOut w k m π h s u i) =
      cubeExpect (fun u ↦ h s (slidingWindow w k u i)) :=
  cubeExpect_comp_turboStreamOut id w k m π h s i

/-! ### Average Code Power, Interleaver Invariance, and Exact Table Formula -/

/-- For a rate $R = k / (m k)$ encoder of input length $k > 0$ with $m$ output streams, the
per-symbol normalization factor $(R / k)$ equals $(m k)^{-1}$. -/
theorem rate_div_blockLength_eq_inv {k m : ℕ} (hk : 0 < k) :
    ((k : ℝ) / (m * k : ℝ)) / (k : ℝ) = ((m * k : ℝ))⁻¹ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  by_cases hm : m = 0
  · simp [hm]
  · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    field_simp

/-- Expected average per-coded-symbol power of the $m$-stream non-recursive sliding-window turbo
code parameterized by lookup table $h$ and interleaver $\pi$. -/
def codeAvgPower (w k m : ℕ) (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ) : ℝ :=
  ((m * k : ℝ))⁻¹ * ∑ s : Fin m, ∑ i : Fin k,
    cubeExpect (fun u : Fin k → Bool ↦ turboStreamOut w k m π h s u i ^ 2)

lemma codeAvgPower_def (w k m : ℕ) (π : Equiv.Perm (Fin k))
    (h : Fin m → (Fin w → Bool) → ℝ) :
    codeAvgPower w k m π h =
      ((m * k : ℝ))⁻¹ * ∑ s : Fin m, ∑ i : Fin k,
        cubeExpect (fun u : Fin k → Bool ↦ turboStreamOut w k m π h s u i ^ 2) :=
  by rfl

/-- Average code power is always nonnegative. -/
theorem codeAvgPower_nonneg (w k m : ℕ) (π : Equiv.Perm (Fin k))
    (h : Fin m → (Fin w → Bool) → ℝ) :
    0 ≤ codeAvgPower w k m π h := by
  rw [codeAvgPower_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun i _ ↦ ?_)
  exact cubeExpect_nonneg fun u ↦ sq_nonneg _

/-- Average code power is independent of the choice of interleaver $\pi$. -/
theorem codeAvgPower_indep_interleaver (w k m : ℕ) (π₁ π₂ : Equiv.Perm (Fin k))
    (h : Fin m → (Fin w → Bool) → ℝ) :
    codeAvgPower w k m π₁ h = codeAvgPower w k m π₂ h := by
  simp only [codeAvgPower_def, cubeExpect_comp_turboStreamOut (fun x : ℝ ↦ x ^ 2)]

/-- Zero-pad the first $w - (j + 1)$ entries of a length-$w$ window with `false` and place the
$(j + 1)$-bit vector $v$ in the trailing coordinates. -/
def boundaryPadWindow (w j : ℕ) (v : Fin (j + 1) → Bool) : Fin w → Bool :=
  fun t ↦ if h : w ≤ j + t.val + 1 then v ⟨j + t.val + 1 - w, by omega⟩ else false

lemma boundaryPadWindow_def (w j : ℕ) (v : Fin (j + 1) → Bool) :
    boundaryPadWindow w j v =
      fun t ↦ if h : w ≤ j + t.val + 1 then v ⟨j + t.val + 1 - w, by omega⟩ else false :=
  by rfl

@[simp]
lemma boundaryPadWindow_apply (w j : ℕ) (v : Fin (j + 1) → Bool) (t : Fin w) :
    boundaryPadWindow w j v t =
      if h : w ≤ j + t.val + 1 then v ⟨j + t.val + 1 - w, by omega⟩ else false :=
  by rfl

/-- Leading entries $j + t + 1 < w$ of `boundaryPadWindow` are zero-padded with `false`. -/
lemma boundaryPadWindow_of_lt {w j : ℕ} (v : Fin (j + 1) → Bool) (t : Fin w)
    (h : j + t.val + 1 < w) :
    boundaryPadWindow w j v t = false := by
  have hnot : ¬ w ≤ j + t.val + 1 := Nat.not_le.mpr h
  simp [hnot]

/-- Trailing entries $w \le j + t + 1$ of `boundaryPadWindow` read directly from $v$. -/
lemma boundaryPadWindow_of_ge {w j : ℕ} (v : Fin (j + 1) → Bool) (t : Fin w)
    (h : w ≤ j + t.val + 1) :
    boundaryPadWindow w j v t = v ⟨j + t.val + 1 - w, by omega⟩ := by
  simp [h]

/-- Exact analytic power formula computed directly from the constituent lookup table $h$ by
splitting into $w - 1$ boundary windows and $k + 1 - w$ full interior windows. -/
def powFromTable (w k m : ℕ) (h : Fin m → (Fin w → Bool) → ℝ) : ℝ :=
  ((m * k : ℝ))⁻¹ *
    ((∑ s : Fin m, ∑ j : Fin (w - 1),
        cubeExpect (fun v : Fin (j.val + 1) → Bool ↦ h s (boundaryPadWindow w j.val v) ^ 2)) +
      ((k + 1 - w : ℕ) : ℝ) *
        ∑ s : Fin m, cubeExpect (fun v : Fin w → Bool ↦ h s v ^ 2))

lemma powFromTable_def (w k m : ℕ) (h : Fin m → (Fin w → Bool) → ℝ) :
    powFromTable w k m h =
      ((m * k : ℝ))⁻¹ *
        ((∑ s : Fin m, ∑ j : Fin (w - 1),
            cubeExpect (fun v : Fin (j.val + 1) → Bool ↦ h s (boundaryPadWindow w j.val v) ^ 2)) +
          ((k + 1 - w : ℕ) : ℝ) *
            ∑ s : Fin m, cubeExpect (fun v : Fin w → Bool ↦ h s v ^ 2)) :=
  by rfl

/-- Prefix-reversing involution on $\mathrm{Fin}\,k$ used to shift any contiguous $a$-bit slice
to the $a$-bit prefix. -/
private def revPrefixPerm {k : ℕ} (m : ℕ) (hm : m ≤ k) : Equiv.Perm (Fin k) where
  toFun i := if hi : i.val < m then ⟨m - 1 - i.val, by omega⟩ else i
  invFun i := if hi : i.val < m then ⟨m - 1 - i.val, by omega⟩ else i
  left_inv i := by
    by_cases hi : i.val < m
    · have hi' : m - 1 - i.val < m := by omega
      ext
      simp only [hi, ↓reduceDIte, hi']
      omega
    · ext
      simp only [hi, ↓reduceDIte]
  right_inv i := by
    by_cases hi : i.val < m
    · have hi' : m - 1 - i.val < m := by omega
      ext
      simp only [hi, ↓reduceDIte, hi']
      omega
    · ext
      simp only [hi, ↓reduceDIte]

/-- Projection from $\mathrm{Fin}\,k \to \mathrm{Bool}$ onto any contiguous slice of length $a$
starting at `offset` preserves uniform hypercube expectation. -/
private lemma cubeExpect_slice_proj {k offset a : ℕ} (h : offset + a ≤ k)
    (ψ : (Fin a → Bool) → ℝ) :
    cubeExpect (fun u : Fin k → Bool ↦ ψ (fun t : Fin a ↦ u ⟨offset + t.val, by omega⟩)) =
      cubeExpect ψ := by
  have ha : a ≤ k := by omega
  let π : Equiv.Perm (Fin k) := (revPrefixPerm a ha).trans (revPrefixPerm (offset + a) h)
  have hπ : ∀ t : Fin a, π (Fin.castLE ha t) = ⟨offset + t.val, by omega⟩ := by
    intro t
    have ht1 : t.val < a := t.isLt
    have ht2 : a - 1 - t.val < offset + a := by omega
    ext
    change (if hi : (if hi' : t.val < a then (⟨a - 1 - t.val, by omega⟩ : Fin k)
      else Fin.castLE ha t).val < offset + a
      then (⟨offset + a - 1 - (if hi' : t.val < a then (⟨a - 1 - t.val, by omega⟩ : Fin k)
        else Fin.castLE ha t).val, by omega⟩ : Fin k)
      else _).val = offset + t.val
    simp only [ht1, ↓reduceDIte, ht2]
    omega
  have hrew : (fun u : Fin k → Bool ↦ ψ (fun t : Fin a ↦ u ⟨offset + t.val, by omega⟩)) =
      (fun u : Fin k → Bool ↦
        ψ (fun t : Fin a ↦ interleaveBits π u (Fin.castLE ha t))) := by
    ext u
    congr 1
    ext t
    simp [interleaveBits_apply, hπ t]
  rw [hrew, cubeExpect_interleaveBits π (fun v ↦ ψ (fun t ↦ v (Fin.castLE ha t)))]
  rw [cubeExpect_prefixSplitEquiv k a ha
    (fun u : Fin k → Bool ↦ ψ (fun t : Fin a ↦ u (Fin.castLE ha t)))]
  have hjoin : ∀ (ω : Fin a → Bool) (z : Fin (k - a) → Bool),
      (fun t : Fin a ↦ prefixJoin k a ha ω z (Fin.castLE ha t)) = ω := by
    intro ω z
    ext t
    exact prefixJoin_castLE k a ha ω z t
  simp_rw [hjoin, cubeExpect_const]

/-- For every interior index $w \le i + 1$, `slidingWindow` is measure-preserving from
$\mathrm{Fin}\,k \to \mathrm{Bool}$ onto $\mathrm{Fin}\,w \to \mathrm{Bool}$. -/
theorem cubeExpect_slidingWindow_interior {w k : ℕ} {i : Fin k} (hi : w ≤ i.val + 1)
    (Φ : (Fin w → Bool) → ℝ) :
    cubeExpect (fun u : Fin k → Bool ↦ Φ (slidingWindow w k u i)) = cubeExpect Φ := by
  have hslice : i.val + 1 - w + w ≤ k := by omega
  have hfun : (fun u : Fin k → Bool ↦ Φ (slidingWindow w k u i)) =
      (fun u : Fin k → Bool ↦
        Φ (fun t : Fin w ↦ u ⟨i.val + 1 - w + t.val, by omega⟩)) := by
    ext u
    congr 1
    ext t
    rw [slidingWindow_interior u hi t]
    exact congrArg u (Fin.ext (by dsimp; omega))
  rw [hfun]
  exact cubeExpect_slice_proj hslice Φ

/-- At any index $i \in \mathrm{Fin}\,k$, the expectation of $\Phi(\text{slidingWindow})$ reduces
to an expectation over the $(i + 1)$-bit prefix via `boundaryPadWindow`. -/
theorem cubeExpect_slidingWindow_boundary (w k : ℕ) (i : Fin k) (Φ : (Fin w → Bool) → ℝ) :
    cubeExpect (fun u : Fin k → Bool ↦ Φ (slidingWindow w k u i)) =
      cubeExpect (fun v : Fin (i.val + 1) → Bool ↦ Φ (boundaryPadWindow w i.val v)) := by
  have hslice : 0 + (i.val + 1) ≤ k := by omega
  have hfun : (fun u : Fin k → Bool ↦ Φ (slidingWindow w k u i)) =
      (fun u : Fin k → Bool ↦
        Φ (boundaryPadWindow w i.val
          (fun r : Fin (i.val + 1) ↦ u ⟨0 + r.val, by omega⟩))) := by
    ext u
    congr 1
    ext t
    simp only [slidingWindow_apply, boundaryPadWindow_apply, zero_add]
  rw [hfun]
  exact cubeExpect_slice_proj hslice (fun v ↦ Φ (boundaryPadWindow w i.val v))

/-- General sum-splitting lemma decomposing $\sum_{i < k} \mathbb{E}[\Phi(\text{window}_i)]$ into
$w - 1$ boundary terms and $k + 1 - w$ identical interior terms whenever $0 < w \le k + 1$. -/
private lemma sum_cubeExpect_slidingWindow_split {w k : ℕ} (hw0 : 0 < w) (hwk : w ≤ k + 1)
    (Φ : (Fin w → Bool) → ℝ) :
    (∑ i : Fin k, cubeExpect (fun u : Fin k → Bool ↦ Φ (slidingWindow w k u i))) =
      (∑ j : Fin (w - 1),
          cubeExpect (fun u : Fin k → Bool ↦
            Φ (slidingWindow w k u ⟨j.val, by omega⟩))) +
        ((k + 1 - w : ℕ) : ℝ) * cubeExpect Φ := by
  have hab : (w - 1) + (k + 1 - w) = k := by omega
  let e : Fin ((w - 1) + (k + 1 - w)) ≃ Fin k := finCongr hab
  rw [← e.sum_comp
      (fun i : Fin k ↦ cubeExpect (fun u : Fin k → Bool ↦ Φ (slidingWindow w k u i))),
    Fin.sum_univ_add]
  congr 1
  · have hint : ∀ r : Fin (k + 1 - w),
        cubeExpect (fun u : Fin k → Bool ↦ Φ (slidingWindow w k u (e (Fin.natAdd (w - 1) r)))) =
          cubeExpect Φ := by
      intro r
      apply cubeExpect_slidingWindow_interior
      change w ≤ (w - 1 + r.val) + 1
      omega
    simp_rw [hint]
    simp

/-- Decomposition of average code power into $w - 1$ zero-padded boundary expectations on
$\mathrm{Fin}\,k \to \mathrm{Bool}$ plus $k + 1 - w$ full $w$-bit expectations. -/
theorem codeAvgPower_eq_boundary_add_main {w k : ℕ} (hw0 : 0 < w) (hwk : w ≤ k + 1)
    (m : ℕ) (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ) :
    codeAvgPower w k m π h =
      ((m * k : ℝ))⁻¹ *
        ((∑ s : Fin m, ∑ j : Fin (w - 1),
            cubeExpect (fun u : Fin k → Bool ↦
              h s (slidingWindow w k u ⟨j.val, by omega⟩) ^ 2)) +
          ((k + 1 - w : ℕ) : ℝ) *
            ∑ s : Fin m, cubeExpect (fun v : Fin w → Bool ↦ h s v ^ 2)) := by
  rw [codeAvgPower_def]
  congr 1
  simp_rw [cubeExpect_comp_turboStreamOut (fun x : ℝ ↦ x ^ 2)]
  have hsp : ∀ s : Fin m,
      (∑ i : Fin k, cubeExpect (fun u : Fin k → Bool ↦ h s (slidingWindow w k u i) ^ 2)) =
        (∑ j : Fin (w - 1),
            cubeExpect (fun u : Fin k → Bool ↦ h s (slidingWindow w k u ⟨j.val, by omega⟩) ^ 2)) +
          ((k + 1 - w : ℕ) : ℝ) * cubeExpect (fun v : Fin w → Bool ↦ h s v ^ 2) :=
    fun s ↦ sum_cubeExpect_slidingWindow_split hw0 hwk (fun v ↦ h s v ^ 2)
  simp_rw [hsp]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact analytic power identity: for $0 < w \le k + 1$ and any interleaver $\pi$, average code
power equals `powFromTable`. -/
theorem codeAvgPower_eq_powFromTable {w k : ℕ} (hw0 : 0 < w) (hwk : w ≤ k + 1)
    (m : ℕ) (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ) :
    codeAvgPower w k m π h = powFromTable w k m h := by
  rw [codeAvgPower_eq_boundary_add_main hw0 hwk m π h, powFromTable_def]
  congr 2
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact cubeExpect_slidingWindow_boundary w k ⟨j.val, by omega⟩ (fun v ↦ h s v ^ 2)

/-- Specialization of `codeAvgPower_eq_powFromTable` whenever $0 < w \le k$. -/
theorem codeAvgPower_eq_powFromTable_of_le {w k : ℕ} (hw0 : 0 < w) (hwk : w ≤ k)
    (m : ℕ) (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ) :
    codeAvgPower w k m π h = powFromTable w k m h :=
  codeAvgPower_eq_powFromTable hw0 (by omega) m π h

/-! ### Average Code Mean and Optimal Centering Constant -/

/-- Expected average coded-symbol value (mean) across all $m$ streams and $k$ positions. -/
def codeMean (w k m : ℕ) (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ) : ℝ :=
  ((m * k : ℝ))⁻¹ * ∑ s : Fin m, ∑ i : Fin k,
    cubeExpect (fun u : Fin k → Bool ↦ turboStreamOut w k m π h s u i)

lemma codeMean_def (w k m : ℕ) (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ) :
    codeMean w k m π h =
      ((m * k : ℝ))⁻¹ * ∑ s : Fin m, ∑ i : Fin k,
        cubeExpect (fun u : Fin k → Bool ↦ turboStreamOut w k m π h s u i) :=
  by rfl

/-- Exact analytic formula for the average coded-symbol mean evaluated directly from the lookup
table $h$. -/
def meanFromTable (w k m : ℕ) (h : Fin m → (Fin w → Bool) → ℝ) : ℝ :=
  ((m * k : ℝ))⁻¹ *
    ((∑ s : Fin m, ∑ j : Fin (w - 1),
        cubeExpect (fun v : Fin (j.val + 1) → Bool ↦ h s (boundaryPadWindow w j.val v))) +
      ((k + 1 - w : ℕ) : ℝ) *
        ∑ s : Fin m, cubeExpect (fun v : Fin w → Bool ↦ h s v))

lemma meanFromTable_def (w k m : ℕ) (h : Fin m → (Fin w → Bool) → ℝ) :
    meanFromTable w k m h =
      ((m * k : ℝ))⁻¹ *
        ((∑ s : Fin m, ∑ j : Fin (w - 1),
            cubeExpect (fun v : Fin (j.val + 1) → Bool ↦ h s (boundaryPadWindow w j.val v))) +
          ((k + 1 - w : ℕ) : ℝ) *
            ∑ s : Fin m, cubeExpect (fun v : Fin w → Bool ↦ h s v)) :=
  by rfl

/-- Average code mean is independent of the choice of interleaver $\pi$. -/
theorem codeMean_indep_interleaver (w k m : ℕ) (π₁ π₂ : Equiv.Perm (Fin k))
    (h : Fin m → (Fin w → Bool) → ℝ) :
    codeMean w k m π₁ h = codeMean w k m π₂ h := by
  rw [codeMean_def, codeMean_def]
  simp_rw [cubeExpect_turboStreamOut]

/-- Exact analytic mean identity: for $0 < w \le k + 1$ and any interleaver $\pi$, average code
mean equals `meanFromTable`. -/
theorem codeMean_eq_meanFromTable {w k : ℕ} (hw0 : 0 < w) (hwk : w ≤ k + 1)
    (m : ℕ) (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ) :
    codeMean w k m π h = meanFromTable w k m h := by
  rw [codeMean_def, meanFromTable_def]
  congr 1
  simp_rw [cubeExpect_turboStreamOut]
  have hsp : ∀ s : Fin m,
      (∑ i : Fin k, cubeExpect (fun u : Fin k → Bool ↦ h s (slidingWindow w k u i))) =
        (∑ j : Fin (w - 1),
            cubeExpect (fun u : Fin k → Bool ↦ h s (slidingWindow w k u ⟨j.val, by omega⟩))) +
          ((k + 1 - w : ℕ) : ℝ) * cubeExpect (fun v : Fin w → Bool ↦ h s v) :=
    fun s ↦ sum_cubeExpect_slidingWindow_split hw0 hwk (fun v ↦ h s v)
  simp_rw [hsp]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact cubeExpect_slidingWindow_boundary w k ⟨j.val, by omega⟩ (fun v ↦ h s v)

private lemma turboStreamOut_sub_const (w k m : ℕ) (π : Equiv.Perm (Fin k))
    (h : Fin m → (Fin w → Bool) → ℝ) (c : ℝ) (s : Fin m) (u : Fin k → Bool) (i : Fin k) :
    turboStreamOut w k m π (fun b v ↦ h b v - c) s u i =
      turboStreamOut w k m π h s u i - c := by
  by_cases hs : s.val + 1 < m <;> simp [hs]

private lemma turboStreamOut_div_const (w k m : ℕ) (π : Equiv.Perm (Fin k))
    (h : Fin m → (Fin w → Bool) → ℝ) (S : ℝ) (s : Fin m) (u : Fin k → Bool) (i : Fin k) :
    turboStreamOut w k m π (fun b v ↦ h b v / S) s u i =
      turboStreamOut w k m π h s u i / S := by
  by_cases hs : s.val + 1 < m <;> simp [hs]

/-- Shifting the constituent table $h$ by a constant $c$ shifts `codeMean` by $-c$ when
$0 < m$ and $0 < k$. -/
theorem codeMean_sub_const {w k m : ℕ} (hm : 0 < m) (hk : 0 < k)
    (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ) (c : ℝ) :
    codeMean w k m π (fun s v ↦ h s v - c) = codeMean w k m π h - c := by
  have hmk : (m * k : ℝ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
    (Nat.cast_ne_zero.mpr hk.ne')
  rw [codeMean_def, codeMean_def]
  simp_rw [turboStreamOut_sub_const, cubeExpect_sub, cubeExpect_const, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Dividing the constituent table $h$ by $S$ divides `codeMean` by $S$. -/
theorem codeMean_div_const (w k m : ℕ) (π : Equiv.Perm (Fin k))
    (h : Fin m → (Fin w → Bool) → ℝ) (S : ℝ) :
    codeMean w k m π (fun s v ↦ h s v / S) = codeMean w k m π h / S := by
  rw [codeMean_def, codeMean_def]
  simp_rw [turboStreamOut_div_const, div_eq_mul_inv,
    show ∀ (s : Fin m) (i : Fin k),
        cubeExpect (fun u : Fin k → Bool ↦ turboStreamOut w k m π h s u i * S⁻¹) =
          S⁻¹ * cubeExpect (fun u : Fin k → Bool ↦ turboStreamOut w k m π h s u i) from
      fun s i ↦ by
        simp_rw [mul_comm _ S⁻¹]
        exact cubeExpect_smul S⁻¹ _,
    ← Finset.mul_sum]
  ring

/-- Dividing the constituent table $h$ by $S$ divides `codeAvgPower` by $S^2$. -/
theorem codeAvgPower_div_const (w k m : ℕ) (π : Equiv.Perm (Fin k))
    (h : Fin m → (Fin w → Bool) → ℝ) (S : ℝ) :
    codeAvgPower w k m π (fun s v ↦ h s v / S) = codeAvgPower w k m π h / S ^ 2 := by
  rw [codeAvgPower_def, codeAvgPower_def]
  have hsq : ∀ (s : Fin m) (i : Fin k),
      cubeExpect (fun u : Fin k → Bool ↦ (turboStreamOut w k m π h s u i / S) ^ 2) =
        (S ^ 2)⁻¹ * cubeExpect (fun u : Fin k → Bool ↦ turboStreamOut w k m π h s u i ^ 2) := by
    intro s i
    have hfun : (fun u : Fin k → Bool ↦ (turboStreamOut w k m π h s u i / S) ^ 2) =
        (fun u : Fin k → Bool ↦ (S ^ 2)⁻¹ * turboStreamOut w k m π h s u i ^ 2) := by
      ext u
      ring
    rw [hfun, cubeExpect_smul]
  simp_rw [turboStreamOut_div_const, hsq, ← Finset.mul_sum]
  ring

/-- Quadratic expansion of average code power under a constant translation $h - c$. -/
theorem codeAvgPower_sub_const {w k m : ℕ} (hm : 0 < m) (hk : 0 < k)
    (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ) (c : ℝ) :
    codeAvgPower w k m π (fun s v ↦ h s v - c) =
      codeAvgPower w k m π h - 2 * c * codeMean w k m π h + c ^ 2 := by
  have hmk : (m * k : ℝ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
    (Nat.cast_ne_zero.mpr hk.ne')
  rw [codeAvgPower_def, codeAvgPower_def, codeMean_def]
  have hexp : ∀ (s : Fin m) (i : Fin k),
      cubeExpect (fun u : Fin k → Bool ↦ (turboStreamOut w k m π h s u i - c) ^ 2) =
        cubeExpect (fun u : Fin k → Bool ↦ turboStreamOut w k m π h s u i ^ 2) -
          2 * c * cubeExpect (fun u : Fin k → Bool ↦ turboStreamOut w k m π h s u i) +
            c ^ 2 := by
    intro s i
    have hpt : (fun u : Fin k → Bool ↦ (turboStreamOut w k m π h s u i - c) ^ 2) =
        (fun u : Fin k → Bool ↦
          (turboStreamOut w k m π h s u i ^ 2 -
            (2 * c) * turboStreamOut w k m π h s u i) + c ^ 2) := by
      ext u
      ring
    rw [hpt, cubeExpect_add, cubeExpect_sub, cubeExpect_smul, cubeExpect_const]
  simp_rw [turboStreamOut_sub_const, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Completed-square decomposition of `codeAvgPower` around `codeMean`. -/
theorem codeAvgPower_sub_const_eq_sq_add {w k m : ℕ} (hm : 0 < m) (hk : 0 < k)
    (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ) (c : ℝ) :
    codeAvgPower w k m π (fun s v ↦ h s v - c) =
      (c - codeMean w k m π h) ^ 2 +
        codeAvgPower w k m π (fun s v ↦ h s v - codeMean w k m π h) := by
  rw [codeAvgPower_sub_const hm hk π h c, codeAvgPower_sub_const hm hk π h (codeMean w k m π h)]
  ring

/-- Centering at `codeMean` globally minimizes `c ↦ codeAvgPower w k m π (h - c)`. -/
theorem codeAvgPower_sub_codeMean_le {w k m : ℕ} (hm : 0 < m) (hk : 0 < k)
    (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ) (c : ℝ) :
    codeAvgPower w k m π (fun s v ↦ h s v - codeMean w k m π h) ≤
      codeAvgPower w k m π (fun s v ↦ h s v - c) := by
  rw [codeAvgPower_sub_const_eq_sq_add hm hk π h c]
  linarith [sq_nonneg (c - codeMean w k m π h)]

/-- `c = codeMean w k m π h` is the unique global minimizer of `codeAvgPower w k m π (h - c)`. -/
theorem codeAvgPower_sub_eq_min_iff {w k m : ℕ} (hm : 0 < m) (hk : 0 < k)
    (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ) (c : ℝ) :
    codeAvgPower w k m π (fun s v ↦ h s v - c) =
      codeAvgPower w k m π (fun s v ↦ h s v - codeMean w k m π h) ↔
        c = codeMean w k m π h := by
  rw [codeAvgPower_sub_const_eq_sq_add hm hk π h c]
  constructor
  · intro heq
    have hsq : (c - codeMean w k m π h) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hc
    simp [hc]

/-! ### Printed Algorithm 3 Disproof and Square-Root Repair -/

/-- Verbatim printed power-constraint procedure: center $h$ by $C = \text{meanFromTable}$ and
divide directly by the centered table power $S = \text{powFromTable}(h - C)$ without taking a
square root. -/
def constrainPowerPrinted (w k m : ℕ) (h : Fin m → (Fin w → Bool) → ℝ) :
    Fin m → (Fin w → Bool) → ℝ :=
  let C := meanFromTable w k m h
  let S := powFromTable w k m (fun s v ↦ h s v - C)
  fun s v ↦ (h s v - C) / S

lemma constrainPowerPrinted_def (w k m : ℕ) (h : Fin m → (Fin w → Bool) → ℝ) :
    constrainPowerPrinted w k m h =
      let C := meanFromTable w k m h
      let S := powFromTable w k m (fun s v ↦ h s v - C)
      fun s v ↦ (h s v - C) / S :=
  by rfl

@[simp]
lemma constrainPowerPrinted_apply (w k m : ℕ) (h : Fin m → (Fin w → Bool) → ℝ)
    (s : Fin m) (v : Fin w → Bool) :
    constrainPowerPrinted w k m h s v =
      (h s v - meanFromTable w k m h) /
        powFromTable w k m (fun b u ↦ h b u - meanFromTable w k m h) :=
  by rfl

/-- Because `constrainPowerPrinted` divides by $S$ rather than $\sqrt{S}$, its output has average
code power $1 / S$ whenever $S \ne 0$ and $0 < w \le k + 1$. -/
theorem codeAvgPower_constrainPowerPrinted_eq_inv {w k m : ℕ} (hw0 : 0 < w) (hwk : w ≤ k + 1)
    (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ)
    (hS : powFromTable w k m (fun s v ↦ h s v - meanFromTable w k m h) ≠ 0) :
    codeAvgPower w k m π (constrainPowerPrinted w k m h) =
      1 / powFromTable w k m (fun s v ↦ h s v - meanFromTable w k m h) := by
  rw [constrainPowerPrinted_def]
  dsimp only
  rw [codeAvgPower_div_const, codeAvgPower_eq_powFromTable hw0 hwk]
  field_simp

/-- Under $S \ne 0$ and $0 < w \le k + 1$, `constrainPowerPrinted` produces unit average power if
and only if the centered encoder already had unit power ($S = 1$). -/
theorem codeAvgPower_constrainPowerPrinted_eq_one_iff {w k m : ℕ} (hw0 : 0 < w)
    (hwk : w ≤ k + 1) (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ)
    (hS : powFromTable w k m (fun s v ↦ h s v - meanFromTable w k m h) ≠ 0) :
    codeAvgPower w k m π (constrainPowerPrinted w k m h) = 1 ↔
      powFromTable w k m (fun s v ↦ h s v - meanFromTable w k m h) = 1 := by
  rw [codeAvgPower_constrainPowerPrinted_eq_inv hw0 hwk π h hS]
  constructor
  · intro h1
    exact ((div_eq_one_iff_eq hS).mp h1).symm
  · intro h1
    rw [h1, div_one]

/-- Rate-$1/3$, window-$5$ generator table $h^{(s)}(v) = \pm 2$ determined by the active current
bit $v_4$, serving as a concrete counterexample to `constrainPowerPrinted`. -/
def erratumTurboGen : Fin 3 → (Fin 5 → Bool) → ℝ :=
  fun _ v ↦ if v 4 then -2 else 2

lemma erratumTurboGen_def :
    erratumTurboGen = fun (_ : Fin 3) (v : Fin 5 → Bool) ↦ if v 4 then (-2 : ℝ) else 2 :=
  by rfl

@[simp]
lemma erratumTurboGen_apply (s : Fin 3) (v : Fin 5 → Bool) :
    erratumTurboGen s v = if v 4 then -2 else 2 :=
  by rfl

private lemma cubeExpect_ite_coord {n : ℕ} (idx : Fin n) (a : ℝ) :
    cubeExpect (fun v : Fin n → Bool ↦ if v idx then -a else a) = 0 := by
  rw [cubeExpect_split_coord idx]
  simp

/-- Disproof of `constrainPowerPrinted` at the exact rate-$1/3$ ($m = 3$), memory-$4$ ($w = 5$)
parameters for both short training length $k = 16$ and decoding length $k = 100$: `meanFromTable`
is $0$, `powFromTable` is $4$, and `constrainPowerPrinted` yields average code power $1 / 4 \ne 1$
for every interleaver. -/
theorem constrainPowerPrinted_counterexample (π₁₆ : Equiv.Perm (Fin 16))
    (π₁₀₀ : Equiv.Perm (Fin 100)) :
    meanFromTable 5 16 3 erratumTurboGen = 0 ∧
      powFromTable 5 16 3 erratumTurboGen = 4 ∧
      codeAvgPower 5 16 3 π₁₆ (constrainPowerPrinted 5 16 3 erratumTurboGen) = 1 / 4 ∧
      codeAvgPower 5 16 3 π₁₆ (constrainPowerPrinted 5 16 3 erratumTurboGen) ≠ 1 ∧
      meanFromTable 5 100 3 erratumTurboGen = 0 ∧
      powFromTable 5 100 3 erratumTurboGen = 4 ∧
      codeAvgPower 5 100 3 π₁₀₀ (constrainPowerPrinted 5 100 3 erratumTurboGen) = 1 / 4 ∧
      codeAvgPower 5 100 3 π₁₀₀ (constrainPowerPrinted 5 100 3 erratumTurboGen) ≠ 1 := by
  have hmean : ∀ k : ℕ, meanFromTable 5 k 3 erratumTurboGen = 0 := by
    intro k
    rw [meanFromTable_def]
    have hbnd : ∀ (s : Fin 3) (j : Fin 4),
        cubeExpect (fun v : Fin (j.val + 1) → Bool ↦
          erratumTurboGen s (boundaryPadWindow 5 j.val v)) = 0 := by
      intro s j
      have hpad : (fun v : Fin (j.val + 1) → Bool ↦
          erratumTurboGen s (boundaryPadWindow 5 j.val v)) =
          (fun v : Fin (j.val + 1) → Bool ↦
            if v ⟨j.val, Nat.lt_succ_self j.val⟩ then (-2 : ℝ) else 2) := by
        ext v
        have hge : 5 ≤ j.val + (4 : Fin 5).val + 1 := by change 5 ≤ j.val + 4 + 1; omega
        rw [erratumTurboGen_apply, boundaryPadWindow_of_ge v 4 hge]
        have hidx : (⟨j.val + (4 : Fin 5).val + 1 - 5, by omega⟩ : Fin (j.val + 1)) =
            ⟨j.val, Nat.lt_succ_self j.val⟩ := by
          ext; change j.val + 4 + 1 - 5 = j.val; omega
        rw [hidx]
      rw [hpad]
      exact cubeExpect_ite_coord ⟨j.val, Nat.lt_succ_self j.val⟩ 2
    have hmain : ∀ s : Fin 3, cubeExpect (fun v : Fin 5 → Bool ↦ erratumTurboGen s v) = 0 :=
      fun _ ↦ cubeExpect_ite_coord 4 2
    simp_rw [hbnd, hmain]
    simp
  have hsq : ∀ (s : Fin 3) (w' : Fin 5 → Bool), erratumTurboGen s w' ^ 2 = 4 := by
    intro s w'
    rw [erratumTurboGen_apply]
    cases w' 4 <;> norm_num
  have hpow16 : powFromTable 5 16 3 erratumTurboGen = 4 := by
    rw [powFromTable_def]
    simp_rw [hsq, cubeExpect_const]
    norm_num
  have hpow100 : powFromTable 5 100 3 erratumTurboGen = 4 := by
    rw [powFromTable_def]
    simp_rw [hsq, cubeExpect_const]
    norm_num
  have hsub16 : (fun s v ↦ erratumTurboGen s v - meanFromTable 5 16 3 erratumTurboGen) =
      erratumTurboGen := by
    ext s v; simp [hmean 16]
  have hsub100 : (fun s v ↦ erratumTurboGen s v - meanFromTable 5 100 3 erratumTurboGen) =
      erratumTurboGen := by
    ext s v; simp [hmean 100]
  have hc16 : codeAvgPower 5 16 3 π₁₆ (constrainPowerPrinted 5 16 3 erratumTurboGen) = 1 / 4 := by
    rw [codeAvgPower_constrainPowerPrinted_eq_inv (by omega) (by omega) π₁₆ erratumTurboGen
      (by rw [hsub16, hpow16]; norm_num), hsub16, hpow16]
  have hc100 :
      codeAvgPower 5 100 3 π₁₀₀ (constrainPowerPrinted 5 100 3 erratumTurboGen) = 1 / 4 := by
    rw [codeAvgPower_constrainPowerPrinted_eq_inv (by omega) (by omega) π₁₀₀ erratumTurboGen
      (by rw [hsub100, hpow100]; norm_num), hsub100, hpow100]
  exact ⟨hmean 16, hpow16, hc16, by rw [hc16]; norm_num,
    hmean 100, hpow100, hc100, by rw [hc100]; norm_num⟩

/-- Repaired analytic power-constraint normalization: center $h$ by $C = \text{meanFromTable}$ and
rescale by $S = \sqrt{\text{powFromTable}(h - C)}$. -/
def constrainPowerRepaired (w k m : ℕ) (h : Fin m → (Fin w → Bool) → ℝ) :
    Fin m → (Fin w → Bool) → ℝ :=
  let C := meanFromTable w k m h
  let S := Real.sqrt (powFromTable w k m (fun s v ↦ h s v - C))
  fun s v ↦ (h s v - C) / S

lemma constrainPowerRepaired_def (w k m : ℕ) (h : Fin m → (Fin w → Bool) → ℝ) :
    constrainPowerRepaired w k m h =
      let C := meanFromTable w k m h
      let S := Real.sqrt (powFromTable w k m (fun s v ↦ h s v - C))
      fun s v ↦ (h s v - C) / S :=
  by rfl

@[simp]
lemma constrainPowerRepaired_apply (w k m : ℕ) (h : Fin m → (Fin w → Bool) → ℝ)
    (s : Fin m) (v : Fin w → Bool) :
    constrainPowerRepaired w k m h s v =
      (h s v - meanFromTable w k m h) /
        Real.sqrt (powFromTable w k m (fun b u ↦ h b u - meanFromTable w k m h)) :=
  by rfl

/-- Necessary and sufficient non-degeneracy condition for the centered table power to be strictly
positive: the encoder takes at least two distinct output values across $(s, i, u)$. -/
theorem powFromTable_centered_pos_iff {w k m : ℕ} (hm : 0 < m) (hk : 0 < k) (hw0 : 0 < w)
    (hwk : w ≤ k + 1) (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ) :
    0 < powFromTable w k m (fun s v ↦ h s v - meanFromTable w k m h) ↔
      ∃ (s₁ s₂ : Fin m) (i₁ i₂ : Fin k) (u₁ u₂ : Fin k → Bool),
        turboStreamOut w k m π h s₁ u₁ i₁ ≠ turboStreamOut w k m π h s₂ u₂ i₂ := by
  let C := meanFromTable w k m h
  rw [← codeAvgPower_eq_powFromTable hw0 hwk m π (fun s v ↦ h s v - C)]
  have hmk_pos : (0 : ℝ) < ((m * k : ℝ))⁻¹ :=
    inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hk))
  constructor
  · intro hpos
    by_contra hconst
    push Not at hconst
    let s₀ : Fin m := ⟨0, hm⟩
    let i₀ : Fin k := ⟨0, hk⟩
    let u₀ : Fin k → Bool := fun _ ↦ false
    let c₀ : ℝ := turboStreamOut w k m π h s₀ u₀ i₀
    have hall : ∀ s i u, turboStreamOut w k m π h s u i = c₀ :=
      fun s i u ↦ hconst s s₀ i i₀ u u₀
    have hC : C = c₀ := by
      change meanFromTable w k m h = c₀
      rw [← codeMean_eq_meanFromTable hw0 hwk m π h, codeMean_def]
      simp_rw [hall, cubeExpect_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hmk0 : (m * k : ℝ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
        (Nat.cast_ne_zero.mpr hk.ne')
      field_simp
    have hzero : codeAvgPower w k m π (fun s v ↦ h s v - C) = 0 := by
      rw [codeAvgPower_def]
      simp_rw [turboStreamOut_sub_const, hall, hC, sub_self, zero_pow two_ne_zero,
        cubeExpect_const]
      simp
    linarith
  · rintro ⟨s₁, s₂, i₁, i₂, u₁, u₂, hne⟩
    have hex : ∃ (s : Fin m) (i : Fin k) (u : Fin k → Bool),
        turboStreamOut w k m π h s u i ≠ C := by
      by_cases h1 : turboStreamOut w k m π h s₁ u₁ i₁ = C
      · exact ⟨s₂, i₂, u₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
      · exact ⟨s₁, i₁, u₁, h1⟩
    rcases hex with ⟨s, i, u, huC⟩
    rw [codeAvgPower_def]
    refine mul_pos hmk_pos ?_
    have hterm_pos :
        0 < cubeExpect (fun u' : Fin k → Bool ↦
          turboStreamOut w k m π (fun b v ↦ h b v - C) s u' i ^ 2) := by
      have hnn : 0 ≤ cubeExpect (fun u' : Fin k → Bool ↦
          turboStreamOut w k m π (fun b v ↦ h b v - C) s u' i ^ 2) :=
        cubeExpect_nonneg fun _ ↦ sq_nonneg _
      refine lt_of_le_of_ne hnn fun h0 ↦ ?_
      have hall0 := (cubeExpect_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)).mp h0.symm u
      rw [turboStreamOut_sub_const, sq_eq_zero_iff, sub_eq_zero] at hall0
      exact huC hall0
    have hinner_pos :
        0 < ∑ i' : Fin k, cubeExpect (fun u' : Fin k → Bool ↦
          turboStreamOut w k m π (fun b v ↦ h b v - C) s u' i' ^ 2) :=
      Finset.sum_pos' (fun i' _ ↦ cubeExpect_nonneg fun _ ↦ sq_nonneg _)
        ⟨i, Finset.mem_univ i, hterm_pos⟩
    exact Finset.sum_pos'
      (fun s' _ ↦ Finset.sum_nonneg fun i' _ ↦ cubeExpect_nonneg fun _ ↦ sq_nonneg _)
      ⟨s, Finset.mem_univ s, hinner_pos⟩

/-- In particular, if any single stream and position takes two distinct values as the input block
varies, the centered table power is strictly positive. -/
theorem powFromTable_centered_pos_of_ne {w k m : ℕ} (hw0 : 0 < w) (hwk : w ≤ k + 1)
    (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ)
    (hne : ∃ (s : Fin m) (i : Fin k) (u₁ u₂ : Fin k → Bool),
      turboStreamOut w k m π h s u₁ i ≠ turboStreamOut w k m π h s u₂ i) :
    0 < powFromTable w k m (fun s v ↦ h s v - meanFromTable w k m h) := by
  rcases hne with ⟨s, i, u₁, u₂, h12⟩
  exact (powFromTable_centered_pos_iff (Nat.zero_lt_of_lt s.isLt) (Nat.zero_lt_of_lt i.isLt)
    hw0 hwk π h).mpr ⟨s, s, i, i, u₁, u₂, h12⟩

/-- Correctness of `constrainPowerRepaired`: whenever $0 < m$, $0 < k$, $0 < w \le k + 1$, and the
centered table power is strictly positive, the normalized encoder has exact mean $0$ and exact
average power $1$ for every interleaver $\pi$. -/
theorem constrainPowerRepaired_spec {w k m : ℕ} (hm : 0 < m) (hk : 0 < k) (hw0 : 0 < w)
    (hwk : w ≤ k + 1) (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ)
    (hpos : 0 < powFromTable w k m (fun s v ↦ h s v - meanFromTable w k m h)) :
    codeMean w k m π (constrainPowerRepaired w k m h) = 0 ∧
      codeAvgPower w k m π (constrainPowerRepaired w k m h) = 1 := by
  rw [constrainPowerRepaired_def]
  dsimp only
  constructor
  · rw [codeMean_div_const, codeMean_sub_const hm hk, codeMean_eq_meanFromTable hw0 hwk,
      sub_self, zero_div]
  · rw [codeAvgPower_div_const, codeAvgPower_eq_powFromTable hw0 hwk, Real.sq_sqrt hpos.le,
      div_self hpos.ne']

/-- Optimality and uniqueness of the centering and rescaling constants in
`constrainPowerRepaired`: among all pairs $(c, s)$ with $0 < s$ producing unit average code power
for $(h - c) / s$, the scale $s$ is bounded below by
$\sqrt{\text{powFromTable}(h - \text{meanFromTable})}$, with equality if and only if
$c = \text{meanFromTable}$. -/
theorem constrainPowerRepaired_min_scale {w k m : ℕ} (hm : 0 < m) (hk : 0 < k) (hw0 : 0 < w)
    (hwk : w ≤ k + 1) (π : Equiv.Perm (Fin k)) (h : Fin m → (Fin w → Bool) → ℝ) {c s : ℝ}
    (hs : 0 < s) (hunit : codeAvgPower w k m π (fun b v ↦ (h b v - c) / s) = 1) :
    Real.sqrt (powFromTable w k m (fun b v ↦ h b v - meanFromTable w k m h)) ≤ s ∧
      (s = Real.sqrt (powFromTable w k m (fun b v ↦ h b v - meanFromTable w k m h)) ↔
        c = meanFromTable w k m h) := by
  let C := meanFromTable w k m h
  let P := powFromTable w k m (fun b v ↦ h b v - C)
  have hC : codeMean w k m π h = C := codeMean_eq_meanFromTable hw0 hwk m π h
  have hP : codeAvgPower w k m π (fun b v ↦ h b v - C) = P :=
    codeAvgPower_eq_powFromTable hw0 hwk m π (fun b v ↦ h b v - C)
  have hP_nn : 0 ≤ P := hP ▸ codeAvgPower_nonneg w k m π (fun b v ↦ h b v - C)
  rw [codeAvgPower_div_const] at hunit
  have hs2 : s ^ 2 = (c - C) ^ 2 + P := by
    have h1 : codeAvgPower w k m π (fun b v ↦ h b v - c) = s ^ 2 := by
      have hs0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
      exact (div_eq_iff hs0).mp hunit |>.trans (one_mul _)
    rw [codeAvgPower_sub_const_eq_sq_add hm hk π h c, hC, hP] at h1
    exact h1.symm
  have hle : Real.sqrt P ≤ s := by
    rw [← Real.sqrt_sq hs.le]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (c - C)])
  refine ⟨hle, ?_⟩
  constructor
  · intro hseq
    have hsqeq : s ^ 2 = P := by rw [hseq, Real.sq_sqrt hP_nn]
    have hczero : (c - C) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hczero)
  · intro hceq
    have hs2P : s ^ 2 = P := by rw [hs2, hceq, sub_self, zero_pow two_ne_zero, zero_add]
    change s = Real.sqrt P
    rw [← hs2P, Real.sqrt_sq hs.le]

/-! ### Block-Length Re-Normalization and Active-Bit Parity Initialization -/

/-- Window-$5$, $3$-stream constituent table gated by memory-lag-$4$ bit $v_0$ and signed by
current bit $v_4$, illustrating boundary-fraction power drift across block lengths. -/
def blockLengthDriftGen : Fin 3 → (Fin 5 → Bool) → ℝ :=
  fun _ v ↦ if v 0 then (if v 4 then -1 else 1) else 0

lemma blockLengthDriftGen_def :
    blockLengthDriftGen =
      fun (_ : Fin 3) (v : Fin 5 → Bool) ↦ if v 0 then (if v 4 then (-1 : ℝ) else 1) else 0 :=
  by rfl

@[simp]
lemma blockLengthDriftGen_apply (s : Fin 3) (v : Fin 5 → Bool) :
    blockLengthDriftGen s v = if v 0 then (if v 4 then -1 else 1) else 0 :=
  by rfl

/-- A generator normalized via `constrainPowerRepaired` to unit average power at encoder training
length $k = 16$ need not retain unit power at decoder training length $k = 100$ ($32 / 25 \ne 1$),
whereas re-applying `constrainPowerRepaired` at $k = 100$ restores zero mean and unit power. -/
theorem blockLength_renormalization_needed (π₁₆ : Equiv.Perm (Fin 16))
    (π₁₀₀ : Equiv.Perm (Fin 100)) :
    let h₁₆ := constrainPowerRepaired 5 16 3 blockLengthDriftGen
    codeMean 5 16 3 π₁₆ h₁₆ = 0 ∧
      codeAvgPower 5 16 3 π₁₆ h₁₆ = 1 ∧
      codeAvgPower 5 100 3 π₁₀₀ h₁₆ = 32 / 25 ∧
      codeAvgPower 5 100 3 π₁₀₀ h₁₆ ≠ 1 ∧
      codeMean 5 100 3 π₁₀₀ (constrainPowerRepaired 5 100 3 h₁₆) = 0 ∧
      codeAvgPower 5 100 3 π₁₀₀ (constrainPowerRepaired 5 100 3 h₁₆) = 1 := by
  intro h₁₆
  have hbnd0 : ∀ (s : Fin 3) (j : Fin 4) (v : Fin (j.val + 1) → Bool),
      blockLengthDriftGen s (boundaryPadWindow 5 j.val v) = 0 := by
    intro s j v
    have hlt : j.val + (0 : Fin 5).val + 1 < 5 := by change j.val + 0 + 1 < 5; omega
    rw [blockLengthDriftGen_apply, boundaryPadWindow_of_lt v 0 hlt]
    simp
  have hmean : ∀ k : ℕ, meanFromTable 5 k 3 blockLengthDriftGen = 0 := by
    intro k
    rw [meanFromTable_def]
    have hmain : ∀ s : Fin 3,
        cubeExpect (fun v : Fin 5 → Bool ↦ blockLengthDriftGen s v) = 0 := by
      intro s
      let E := cubeExpect (fun v : Fin 5 → Bool ↦ blockLengthDriftGen s v)
      have hflip : E = -E := by
        calc
          E = cubeExpect (fun v : Fin 5 → Bool ↦ blockLengthDriftGen s (flipCoord 4 v)) :=
            (cubeExpect_flipCoord 4 _).symm
          _ = cubeExpect (fun v : Fin 5 → Bool ↦ -blockLengthDriftGen s v) := by
            congr 1
            ext v
            rw [blockLengthDriftGen_apply, blockLengthDriftGen_apply,
              flipCoord_of_ne v (by decide : (0 : Fin 5) ≠ 4), flipCoord_same]
            cases v 0 <;> cases v 4 <;> norm_num
          _ = -E := cubeExpect_neg _
      linarith
    simp_rw [hbnd0, hmain]
    simp
  have hmain_sq : ∀ s : Fin 3,
      cubeExpect (fun v : Fin 5 → Bool ↦ blockLengthDriftGen s v ^ 2) = 1 / 2 := by
    intro s
    have hsq : (fun v : Fin 5 → Bool ↦ blockLengthDriftGen s v ^ 2) =
        (fun v : Fin 5 → Bool ↦ if v 0 then (1 : ℝ) else 0) := by
      ext v
      rw [blockLengthDriftGen_apply]
      cases v 0 <;> cases v 4 <;> norm_num
    rw [hsq, cubeExpect_split_coord (0 : Fin 5)]
    simp only [Function.update_self]
    norm_num
  have hsub16 : (fun s v ↦ blockLengthDriftGen s v - meanFromTable 5 16 3 blockLengthDriftGen) =
      blockLengthDriftGen := by
    ext s v; simp [hmean 16]
  have hpow16 : powFromTable 5 16 3 blockLengthDriftGen = 3 / 8 := by
    rw [powFromTable_def]
    simp only [hbnd0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, cubeExpect_const,
      Finset.sum_const_zero, zero_add, hmain_sq]
    norm_num
  have hpow100 : powFromTable 5 100 3 blockLengthDriftGen = 12 / 25 := by
    rw [powFromTable_def]
    simp only [hbnd0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, cubeExpect_const,
      Finset.sum_const_zero, zero_add, hmain_sq]
    norm_num
  have hpos16 :
      0 < powFromTable 5 16 3
        (fun s v ↦ blockLengthDriftGen s v - meanFromTable 5 16 3 blockLengthDriftGen) := by
    rw [hsub16, hpow16]; norm_num
  obtain ⟨hm16, hp16⟩ :=
    constrainPowerRepaired_spec (by omega) (by omega) (by omega) (by omega) π₁₆
      blockLengthDriftGen hpos16
  have hh16_eq : h₁₆ = fun s v ↦ blockLengthDriftGen s v / Real.sqrt (3 / 8) := by
    ext s v
    change constrainPowerRepaired 5 16 3 blockLengthDriftGen s v =
      blockLengthDriftGen s v / Real.sqrt (3 / 8)
    rw [constrainPowerRepaired_apply, hsub16, hpow16, hmean 16, sub_zero]
  have hp100_drift : codeAvgPower 5 100 3 π₁₀₀ h₁₆ = 32 / 25 := by
    rw [hh16_eq, codeAvgPower_div_const, codeAvgPower_eq_powFromTable (by omega) (by omega),
      hpow100, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos100 :
      0 < powFromTable 5 100 3 (fun s v ↦ h₁₆ s v - meanFromTable 5 100 3 h₁₆) := by
    rw [← codeAvgPower_eq_powFromTable (by omega) (by omega) 3 π₁₀₀,
      ← codeMean_eq_meanFromTable (by omega) (by omega) 3 π₁₀₀]
    have hm100_zero : codeMean 5 100 3 π₁₀₀ h₁₆ = 0 := by
      rw [hh16_eq, codeMean_div_const, codeMean_eq_meanFromTable (by omega) (by omega),
        hmean 100, zero_div]
    have hsub_h16 : (fun s v ↦ h₁₆ s v - codeMean 5 100 3 π₁₀₀ h₁₆) = h₁₆ := by
      ext s v; simp [hm100_zero]
    rw [hsub_h16, hp100_drift]
    norm_num
  obtain ⟨hm100, hp100⟩ :=
    constrainPowerRepaired_spec (by omega) (by omega) (by omega) (by omega) π₁₀₀ h₁₆ hpos100
  exact ⟨hm16, hp16, hp100_drift, by rw [hp100_drift]; norm_num, hm100, hp100⟩

/-- Coordinate influence of $j$ on a signed Walsh parity $(v \mapsto \pm \chi_S(v))$ is nonzero
if and only if $j \in S$ (in which case it equals $1$). -/
theorem coordInf_signedWalshParity_ne_zero_iff {w : ℕ} (j : Fin w) (sgn : Bool)
    (S : Finset (Fin w)) :
    coordInf j (fun v : Fin w → Bool ↦ (if sgn then (-1 : ℝ) else 1) * walshChar S v) ≠ 0 ↔
      j ∈ S := by
  rw [coordInf_eq_sum_fourierCoeff_sq]
  have hfc : ∀ A : Finset (Fin w),
      fourierCoeff (fun v : Fin w → Bool ↦ (if sgn then (-1 : ℝ) else 1) * walshChar S v) A ^ 2 =
        if A = S then 1 else 0 := by
    intro A
    rw [fourierCoeff_smul, fourierCoeff_walshChar]
    by_cases hSA : S = A
    · subst hSA
      cases sgn <;> norm_num
    · have hAS : A ≠ S := Ne.symm hSA
      simp [hSA, hAS]
  simp_rw [hfc]
  rw [Finset.sum_ite_eq']
  simp

/-- Flipping input bit $i$ in $u$ flips solely the final coordinate $w - 1$ of `slidingWindow` at
step $i$. -/
private lemma slidingWindow_flipCoord_self {w k : ℕ} (hw : 0 < w) (u : Fin k → Bool)
    (i : Fin k) :
    slidingWindow w k (flipCoord i u) i =
      flipCoord ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩ (slidingWindow w k u i) := by
  let lastIdx : Fin w := ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩
  ext t
  by_cases ht : t = lastIdx
  · subst ht
    rw [slidingWindow_last hw, flipCoord_same, flipCoord_same, slidingWindow_last hw]
  · rw [flipCoord_of_ne _ ht]
    have hlt : t.val + 1 < w := by
      have hne : t.val ≠ w - 1 := fun hv ↦ ht (Fin.ext hv)
      omega
    by_cases hge : w ≤ i.val + t.val + 1
    · rw [slidingWindow_of_ge _ i t hge, slidingWindow_of_ge _ i t hge]
      have hidx_ne : (⟨i.val + t.val + 1 - w, by omega⟩ : Fin k) ≠ i := by
        intro heq
        have hv : i.val + t.val + 1 - w = i.val := congrArg Fin.val heq
        omega
      exact flipCoord_of_ne u hidx_ne
    · have hlt' : i.val + t.val + 1 < w := Nat.not_le.mp hge
      rw [slidingWindow_of_lt _ i t hlt', slidingWindow_of_lt _ i t hlt']

private lemma walshChar_flipCoord_of_mem {w : ℕ} {j : Fin w} {S : Finset (Fin w)} (hj : j ∈ S)
    (v : Fin w → Bool) :
    walshChar S (flipCoord j v) = -walshChar S v := by
  rw [← Finset.insert_erase hj, walshChar_insert (Finset.notMem_erase j S),
    walshChar_insert (Finset.notMem_erase j S), flipCoord_same,
    CommunicationComplexity.boolSign_not]
  have herase : walshChar (S.erase j) (flipCoord j v) = walshChar (S.erase j) v := by
    rw [walshChar_def, walshChar_def]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [flipCoord_of_ne v (Finset.ne_of_mem_erase hr)]
  rw [herase]
  ring

/-- Active-bit Walsh parity initialization guarantee: if every stream $h^{(s)}$ is a signed Walsh
parity on $\mathrm{Fin}\,w \to \mathrm{Bool}$ in which the $w$-th input bit ($w - 1$) has nonzero
influence, then for every $0 < m$, $0 < k$, $0 < w$, and every interleaver $\pi$, the resulting
turbo encoder automatically has exact mean $0$ and exact average power $1$ (even without requiring
$w \le k + 1$). -/
theorem parity_init_zero_mean_unit_power {w k m : ℕ} (hm : 0 < m) (hk : 0 < k) (hw : 0 < w)
    (π : Equiv.Perm (Fin k)) (sgn : Fin m → Bool) (S : Fin m → Finset (Fin w))
    (hinf : ∀ s : Fin m,
      coordInf ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩
        (fun v : Fin w → Bool ↦ (if sgn s then (-1 : ℝ) else 1) * walshChar (S s) v) ≠ 0) :
    let h : Fin m → (Fin w → Bool) → ℝ :=
      fun s v ↦ (if sgn s then (-1 : ℝ) else 1) * walshChar (S s) v
    codeMean w k m π h = 0 ∧ codeAvgPower w k m π h = 1 := by
  intro h
  let lastIdx : Fin w := ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩
  have hmem : ∀ s : Fin m, lastIdx ∈ S s :=
    fun s ↦ (coordInf_signedWalshParity_ne_zero_iff lastIdx (sgn s) (S s)).mp (hinf s)
  constructor
  · rw [codeMean_def]
    have hzero : ∀ (s : Fin m) (i : Fin k),
        cubeExpect (fun u : Fin k → Bool ↦ turboStreamOut w k m π h s u i) = 0 := by
      intro s i
      rw [cubeExpect_turboStreamOut]
      let E := cubeExpect (fun u : Fin k → Bool ↦ h s (slidingWindow w k u i))
      have hflip : E = -E := by
        calc
          E = cubeExpect (fun u : Fin k → Bool ↦
                h s (slidingWindow w k (flipCoord i u) i)) :=
            (cubeExpect_flipCoord i _).symm
          _ = cubeExpect (fun u : Fin k → Bool ↦
                -h s (slidingWindow w k u i)) := by
            congr 1
            ext u
            dsimp only [h]
            rw [slidingWindow_flipCoord_self hw u i, walshChar_flipCoord_of_mem (hmem s)]
            ring
          _ = -E := cubeExpect_neg _
      linarith
    simp_rw [hzero]
    simp
  · rw [codeAvgPower_def]
    have hsq1 : ∀ (s : Fin m) (i : Fin k) (u : Fin k → Bool),
        turboStreamOut w k m π h s u i ^ 2 = 1 := by
      intro s i u
      have hval : ∀ v : Fin w → Bool, h s v ^ 2 = 1 := by
        intro v
        dsimp only [h]
        rw [mul_pow, walshChar_sq, mul_one]
        cases sgn s <;> norm_num
      by_cases hs : s.val + 1 < m <;> simp [hs, hval]
    simp_rw [hsq1, cubeExpect_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hmk0 : (m * k : ℝ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
      (Nat.cast_ne_zero.mpr hk.ne')
    field_simp

/-- Converse sharpness at boundary step $i = 0$: if the final window bit $w - 1$ has zero
influence on a Walsh parity $\chi_S$, then every bit in $S$ falls in the zero-padded prefix at
$i = 0$, so $\chi_S(\text{slidingWindow}(u, 0)) = 1$ identically rather than having mean $0$. -/
theorem parity_without_last_bit_unit_mean_at_zero {w k : ℕ} (hk : 0 < k) (hw : 0 < w)
    (S : Finset (Fin w))
    (hnot : coordInf ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩ (walshChar S) = 0)
    (u : Fin k → Bool) :
    walshChar S (slidingWindow w k u ⟨0, hk⟩) = 1 := by
  let lastIdx : Fin w := ⟨w - 1, Nat.sub_lt hw zero_lt_one⟩
  have hnot_mem : lastIdx ∉ S := by
    intro hmem
    have h1 := (coordInf_signedWalshParity_ne_zero_iff lastIdx false S).mpr hmem
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h1
    exact h1 hnot
  rw [walshChar_def]
  refine Finset.prod_eq_one fun t ht ↦ ?_
  have hlt : 0 + t.val + 1 < w := by
    have hne : t.val ≠ w - 1 := fun hv ↦ hnot_mem ((Fin.ext hv : t = lastIdx) ▸ ht)
    omega
  rw [slidingWindow_of_lt u ⟨0, hk⟩ t hlt, CommunicationComplexity.boolSign_false]

end Papers.arxiv_2305_04347
