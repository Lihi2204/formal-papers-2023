module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Explicit Expressions for Moments of the Duration of a 3-Player Gambler's Ruin",
   arXiv:2309.08762 (arXiv:2309.08762v1), https://arxiv.org/abs/2309.08762. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2309_08762.ThreePlayerChain

/-!
# Continuous `(e₂, e₃)` Poisson Polynomials and Six-Neighbor Laplacian Bounds

This module develops the sparse bivariate `(e₂, e₃)` polynomial representation, the exact
continuous three-player Laplacian `lapE23`, the universal `O((a + b + c)⁻⁴)` six-neighbor
discrete-to-continuous defect bound on `(normE2, normE3)`, and the verified continuous Poisson
polynomial certificates `H₀, ..., H₁₅` needed for the equal-capital three-player moment limits in
`arXiv:2309.08762v1`, proved entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_08762.E23Poly`, `Papers.arxiv_2309_08762.evalE23`,
  `Papers.arxiv_2309_08762.evalE23Q`, `Papers.arxiv_2309_08762.evalE23_ratCast`,
  `Papers.arxiv_2309_08762.divE3`, `Papers.arxiv_2309_08762.evalE23_zero_right_of_divE3`,
  `Papers.arxiv_2309_08762.addTermE23`, `Papers.arxiv_2309_08762.normalizeE23`,
  `Papers.arxiv_2309_08762.subE23`, `Papers.arxiv_2309_08762.isZeroE23`,
  `Papers.arxiv_2309_08762.evalE23_eq_of_isZeroE23_sub`: sparse `(e₂, e₃)` polynomials and sound
  computable normalization.
* `Papers.arxiv_2309_08762.lapTermE23`, `Papers.arxiv_2309_08762.lapE23`: exact continuous
  three-player Laplacian operator in normalized symmetric coordinates `(u, v) = (e₂/e₁², e₃/e₁³)`.
* `Papers.arxiv_2309_08762.normE2`, `Papers.arxiv_2309_08762.normE3`,
  `Papers.arxiv_2309_08762.evalE23_discrete_laplacian_bound`,
  `Papers.arxiv_2309_08762.evalE23_discrete_avg_sub_bound`: normalized coordinates and universal
  discrete-to-continuous six-neighbor Laplacian and averaging defect bounds.
* `Papers.arxiv_2309_08762.threePlayerLeadPoly`,
  `Papers.arxiv_2309_08762.threePlayerLeadPoly_zero`,
  `Papers.arxiv_2309_08762.threePlayerLeadPoly_divE3`,
  `Papers.arxiv_2309_08762.threePlayerLeadPoly_lap_eq`,
  `Papers.arxiv_2309_08762.threePlayerLeadDiagQ`: verified Poisson polynomial certificates
  `H₀, ..., H₁₅` and their exact equal-capital diagonal values.

## Source correspondence

* `main.tex` lines 388–413 (limiting scaled moments of the
  three-player gambler's ruin with equal capitals for `r = 3..15`).
-/

public section

namespace Papers.arxiv_2309_08762

/-! ### Sparse `(e₂, e₃)` polynomial representation and computable normalization -/

section SparseE23Poly

/-- Sparse bivariate polynomial in normalized elementary symmetric variables `(u, v)`, represented
as a list of `((q, r), c)` monomial terms `c * u ^ q * v ^ r`. -/
abbrev E23Poly : Type := List ((ℕ × ℕ) × ℚ)

/-- Real evaluation of a sparse `(u, v)` polynomial. -/
noncomputable def evalE23 (p : E23Poly) (u v : ℝ) : ℝ :=
  (p.map fun t ↦ (t.2 : ℝ) * u ^ t.1.1 * v ^ t.1.2).sum

/-- Definitional unfolding of `evalE23`. -/
theorem evalE23_def (p : E23Poly) (u v : ℝ) :
    evalE23 p u v = (p.map fun t ↦ (t.2 : ℝ) * u ^ t.1.1 * v ^ t.1.2).sum := (rfl)

/-- Evaluation of the empty sparse polynomial is `0`. -/
@[simp] theorem evalE23_nil (u v : ℝ) : evalE23 [] u v = 0 := (rfl)

/-- Evaluation of a cons sparse polynomial splits off the leading term. -/
@[simp] theorem evalE23_cons (t : (ℕ × ℕ) × ℚ) (p : E23Poly) (u v : ℝ) :
    evalE23 (t :: p) u v = (t.2 : ℝ) * u ^ t.1.1 * v ^ t.1.2 + evalE23 p u v := by
  rw [evalE23_def, List.map_cons, List.sum_cons, evalE23_def]

/-- Evaluation of a concatenated sparse polynomial is the sum of evaluations. -/
@[simp] theorem evalE23_append (p q : E23Poly) (u v : ℝ) :
    evalE23 (p ++ q) u v = evalE23 p u v + evalE23 q u v := by
  rw [evalE23_def, List.map_append, List.sum_append, evalE23_def, evalE23_def]

/-- Rational evaluation of a sparse `(u, v)` polynomial. -/
def evalE23Q (p : E23Poly) (u v : ℚ) : ℚ :=
  (p.map fun t ↦ t.2 * u ^ t.1.1 * v ^ t.1.2).sum

/-- Definitional unfolding of `evalE23Q`. -/
theorem evalE23Q_def (p : E23Poly) (u v : ℚ) :
    evalE23Q p u v = (p.map fun t ↦ t.2 * u ^ t.1.1 * v ^ t.1.2).sum := (rfl)

/-- Rational evaluation of the empty sparse polynomial is `0`. -/
@[simp] theorem evalE23Q_nil (u v : ℚ) : evalE23Q [] u v = 0 := (rfl)

/-- Rational evaluation of a cons sparse polynomial splits off the leading term. -/
@[simp] theorem evalE23Q_cons (t : (ℕ × ℕ) × ℚ) (p : E23Poly) (u v : ℚ) :
    evalE23Q (t :: p) u v = t.2 * u ^ t.1.1 * v ^ t.1.2 + evalE23Q p u v := by
  rw [evalE23Q_def, List.map_cons, List.sum_cons, evalE23Q_def]

/-- Rational evaluation of a concatenated sparse polynomial is the sum of evaluations. -/
@[simp] theorem evalE23Q_append (p q : E23Poly) (u v : ℚ) :
    evalE23Q (p ++ q) u v = evalE23Q p u v + evalE23Q q u v := by
  rw [evalE23Q_def, List.map_append, List.sum_append, evalE23Q_def, evalE23Q_def]

/-- Real evaluation at rational coordinates agrees with the cast of rational evaluation. -/
theorem evalE23_ratCast (p : E23Poly) (u v : ℚ) :
    evalE23 p (u : ℝ) (v : ℝ) = (evalE23Q p u v : ℝ) := by
  induction p with
  | nil => simp
  | cons t p ih => rw [evalE23_cons, evalE23Q_cons, ih]; push_cast; ring

/-- Boolean check that every monomial term in `p` has positive `v`-exponent (hence `v ∣ p`). -/
def divE3 (p : E23Poly) : Bool := p.all fun t ↦ decide (0 < t.1.2)

/-- Definitional unfolding of `divE3`. -/
theorem divE3_def (p : E23Poly) : divE3 p = p.all fun t ↦ decide (0 < t.1.2) := (rfl)

/-- If every term of `p` has positive `v`-exponent, then `evalE23 p u 0 = 0`. -/
theorem evalE23_zero_right_of_divE3 {p : E23Poly} (hp : divE3 p = true) (u : ℝ) :
    evalE23 p u 0 = 0 := by
  induction p with
  | nil => simp
  | cons t p ih =>
      rw [divE3_def, List.all_cons, Bool.and_eq_true] at hp
      rw [evalE23_cons, zero_pow (Nat.ne_of_gt (of_decide_eq_true hp.1)), mul_zero, zero_add]
      exact ih hp.2

/-- Insert a monomial `(k, c)` into an `E23Poly`, combining like exponents and dropping zeros. -/
def addTermE23 (k : ℕ × ℕ) (c : ℚ) : E23Poly → E23Poly
  | [] => if c = 0 then [] else [(k, c)]
  | (k', c') :: rest =>
      if k = k' then
        let s := c + c'
        if s = 0 then rest else (k', s) :: rest
      else (k', c') :: addTermE23 k c rest

/-- Combine all like monomials in an `E23Poly` and drop cancelling zero terms. -/
def normalizeE23 (p : E23Poly) : E23Poly := p.foldl (fun acc t ↦ addTermE23 t.1 t.2 acc) []

/-- Difference `p - q` of two sparse `(u, v)` polynomials. -/
def subE23 (p q : E23Poly) : E23Poly := p ++ q.map fun t ↦ (t.1, -t.2)

/-- Computable zero check for a sparse `(u, v)` polynomial after combining like terms. -/
def isZeroE23 (p : E23Poly) : Bool := (normalizeE23 p).isEmpty

/-- Inserting a monomial `(k, c)` with `addTermE23` adds `c * u ^ k.1 * v ^ k.2` to `evalE23`. -/
theorem evalE23_addTermE23 (k : ℕ × ℕ) (c : ℚ) (p : E23Poly) (u v : ℝ) :
    evalE23 (addTermE23 k c p) u v = (c : ℝ) * u ^ k.1 * v ^ k.2 + evalE23 p u v := by
  induction p with
  | nil => dsimp only [addTermE23]; split_ifs with hc <;> simp [hc]
  | cons t rest ih =>
      rcases t with ⟨k', c'⟩; dsimp only [addTermE23]
      split_ifs with hk hs
      · subst hk; have hsum : (c : ℝ) + (c' : ℝ) = 0 := by exact_mod_cast hs
        rw [evalE23_cons]; linear_combination (u ^ k.1 * v ^ k.2) * (-hsum)
      · subst hk; simp only [evalE23_cons, Rat.cast_add]; ring
      · rw [evalE23_cons, evalE23_cons, ih]; ring

private lemma evalE23_foldl_addTerm (p acc : E23Poly) (u v : ℝ) :
    evalE23 (p.foldl (fun a t ↦ addTermE23 t.1 t.2 a) acc) u v =
      evalE23 p u v + evalE23 acc u v := by
  induction p generalizing acc with
  | nil => simp
  | cons t rest ih => rw [List.foldl_cons, ih, evalE23_addTermE23, evalE23_cons]; ring

/-- Normalization preserves real evaluation of any sparse `(u, v)` polynomial. -/
theorem evalE23_normalizeE23 (p : E23Poly) (u v : ℝ) :
    evalE23 (normalizeE23 p) u v = evalE23 p u v := by
  rw [normalizeE23, evalE23_foldl_addTerm, evalE23_nil, add_zero]

private lemma evalE23_neg_map (q : E23Poly) (u v : ℝ) :
    evalE23 (q.map fun t ↦ (t.1, -t.2)) u v = -evalE23 q u v := by
  induction q with
  | nil => simp
  | cons t rest ih =>
      rw [List.map_cons, evalE23_cons, evalE23_cons, ih]; simp only [Rat.cast_neg]; ring

/-- Real evaluation of `subE23 p q` is `evalE23 p u v - evalE23 q u v`. -/
theorem evalE23_subE23 (p q : E23Poly) (u v : ℝ) :
    evalE23 (subE23 p q) u v = evalE23 p u v - evalE23 q u v := by
  rw [subE23, evalE23_append, evalE23_neg_map, sub_eq_add_neg]

/-- Soundness of the computable zero-difference test `isZeroE23 (subE23 p q) = true`. -/
theorem evalE23_eq_of_isZeroE23_sub {p q : E23Poly} (h : isZeroE23 (subE23 p q) = true)
    (u v : ℝ) : evalE23 p u v = evalE23 q u v := by
  have hzero : evalE23 (subE23 p q) u v = 0 := by
    rw [← evalE23_normalizeE23, List.isEmpty_iff.mp h, evalE23_nil]
  rw [evalE23_subE23] at hzero; linarith

/-- Uniform absolute bound for `evalE23 p u v` on the unit square `[-1, 1] × [-1, 1]`. -/
theorem evalE23_bound_unit (p : E23Poly) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → |evalE23 p u v| ≤ B := by
  induction p with
  | nil => exact ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩
  | cons t rest ih =>
      obtain ⟨B, hB, hrest⟩ := ih
      refine ⟨|(t.2 : ℝ)| + B, by positivity, fun u v hu hv ↦ ?_⟩
      rw [evalE23_cons]
      have hterm : |(t.2 : ℝ) * u ^ t.1.1 * v ^ t.1.2| ≤ |(t.2 : ℝ)| := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow]
        have hu' : |u| ^ t.1.1 ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
        have hv' : |v| ^ t.1.2 ≤ 1 := pow_le_one₀ (abs_nonneg v) hv
        calc |(t.2 : ℝ)| * |u| ^ t.1.1 * |v| ^ t.1.2 ≤ |(t.2 : ℝ)| * 1 * 1 := by gcongr
          _ = |(t.2 : ℝ)| := by ring
      exact (abs_add_le _ _).trans (add_le_add hterm (hrest u v hu hv))

end SparseE23Poly

/-! ### Continuous three-player Laplacian operator in `(e₂, e₃)` coordinates -/

section ContinuousLaplacian

/-- Action of the continuous three-player Laplacian `L_e23` on `c * u ^ q * v ^ r`. -/
def lapTermE23 (q r : ℕ) (c : ℚ) : E23Poly :=
  (if 1 ≤ q then [((q - 1, r), c * (q : ℚ))] else []) ++
  (if 1 ≤ r then [((q, r - 1), c * (r : ℚ) / 3)] else []) ++
  (if 2 ≤ q then
    [((q - 2, r), -c * (q : ℚ) * ((q : ℚ) - 1) / 3),
     ((q - 1, r), c * (q : ℚ) * ((q : ℚ) - 1))]
   else []) ++
  (if 1 ≤ q ∧ 1 ≤ r then
    [((q, r - 1), -c * (q : ℚ) * (r : ℚ) / 3),
     ((q - 1, r), 3 * c * (q : ℚ) * (r : ℚ))]
   else []) ++
  (if 2 ≤ r then
    [((q + 2, r - 2), -c * (r : ℚ) * ((r : ℚ) - 1) / 3),
     ((q, r - 1), c * (r : ℚ) * ((r : ℚ) - 1))]
   else [])

/-- Action of the continuous three-player Laplacian `L_e23` on a sparse `(u, v)` polynomial. -/
def lapE23 (p : E23Poly) : E23Poly := p.flatMap fun t ↦ lapTermE23 t.1.1 t.1.2 t.2

/-- Definitional unfolding of `lapE23`. -/
theorem lapE23_def (p : E23Poly) :
    lapE23 p = p.flatMap fun t ↦ lapTermE23 t.1.1 t.1.2 t.2 := (rfl)

/-- Continuous Laplacian of the empty sparse polynomial is empty. -/
@[simp] theorem lapE23_nil : lapE23 [] = [] := (rfl)

/-- Continuous Laplacian distributes over cons. -/
@[simp] theorem lapE23_cons (t : (ℕ × ℕ) × ℚ) (p : E23Poly) :
    lapE23 (t :: p) = lapTermE23 t.1.1 t.1.2 t.2 ++ lapE23 p := (rfl)

/-- Continuous Laplacian distributes over list concatenation. -/
@[simp] theorem lapE23_append (p q : E23Poly) : lapE23 (p ++ q) = lapE23 p ++ lapE23 q := by
  rw [lapE23_def, List.flatMap_append, lapE23_def, lapE23_def]

/-- Closed-form real evaluation of `lapTermE23 q r c` matching the continuous differential
operator `L_e23`. -/
theorem evalE23_lapTermE23 (q r : ℕ) (c : ℚ) (u v : ℝ) :
    evalE23 (lapTermE23 q r c) u v =
      (c : ℝ) *
        ((q : ℝ) * u ^ (q - 1) * v ^ r + ((r : ℝ) / 3) * u ^ q * v ^ (r - 1) -
          ((q : ℝ) * ((q : ℝ) - 1) / 3) * (1 - 3 * u) * u ^ (q - 2) * v ^ r -
          ((q : ℝ) * (r : ℝ) / 3) * (u - 9 * v) * u ^ (q - 1) * v ^ (r - 1) -
          ((r : ℝ) * ((r : ℝ) - 1) / 3) * (u ^ 2 - 3 * v) * u ^ q * v ^ (r - 2)) := by
  have h1 : evalE23 (if 1 ≤ q then [((q - 1, r), c * (q : ℚ))] else []) u v =
      (c : ℝ) * ((q : ℝ) * u ^ (q - 1) * v ^ r) := by rcases q with _ | q <;> simp; ring
  have h2 : evalE23 (if 1 ≤ r then [((q, r - 1), c * (r : ℚ) / 3)] else []) u v =
      (c : ℝ) * (((r : ℝ) / 3) * u ^ q * v ^ (r - 1)) := by rcases r with _ | r <;> simp; ring
  have h3 : evalE23 (if 2 ≤ q then
      [((q - 2, r), -c * (q : ℚ) * ((q : ℚ) - 1) / 3),
       ((q - 1, r), c * (q : ℚ) * ((q : ℚ) - 1))] else []) u v =
      -(c : ℝ) * (((q : ℝ) * ((q : ℝ) - 1) / 3) * (1 - 3 * u) * u ^ (q - 2) * v ^ r) := by
    rcases q with _ | _ | q
    · simp
    · simp
    · split_ifs
      · simp only [show q + 2 - 2 = q by omega, show q + 2 - 1 = q + 1 by omega,
          evalE23_cons, evalE23_nil, add_zero, pow_succ]
        push_cast; ring
      · omega
  have h4 : evalE23 (if 1 ≤ q ∧ 1 ≤ r then
      [((q, r - 1), -c * (q : ℚ) * (r : ℚ) / 3),
       ((q - 1, r), 3 * c * (q : ℚ) * (r : ℚ))] else []) u v =
      -(c : ℝ) * (((q : ℝ) * (r : ℝ) / 3) * (u - 9 * v) * u ^ (q - 1) * v ^ (r - 1)) := by
    rcases q with _ | q
    · simp
    · rcases r with _ | r
      · simp
      · split_ifs
        · simp only [Nat.add_sub_cancel, evalE23_cons, evalE23_nil, add_zero, pow_succ]
          push_cast; ring
        · omega
  have h5 : evalE23 (if 2 ≤ r then
      [((q + 2, r - 2), -c * (r : ℚ) * ((r : ℚ) - 1) / 3),
       ((q, r - 1), c * (r : ℚ) * ((r : ℚ) - 1))] else []) u v =
      -(c : ℝ) * (((r : ℝ) * ((r : ℝ) - 1) / 3) * (u ^ 2 - 3 * v) * u ^ q * v ^ (r - 2)) := by
    rcases r with _ | _ | r
    · simp
    · simp
    · split_ifs
      · simp only [show r + 2 - 2 = r by omega, show r + 2 - 1 = r + 1 by omega,
          evalE23_cons, evalE23_nil, add_zero, pow_succ]
        push_cast; ring
      · omega
  rw [lapTermE23, evalE23_append, evalE23_append, evalE23_append, evalE23_append,
    h1, h2, h3, h4, h5]
  ring

end ContinuousLaplacian

/-! ### Normalized coordinates and universal six-neighbor defect bounds -/

section DiscreteToContinuous

/-- Normalized second elementary symmetric coordinate `(ab + bc + ca) / (a + b + c)²`. -/
noncomputable def normE2 (a b c : ℕ) : ℝ :=
  ((a : ℝ) * b + b * c + c * a) / ((a : ℝ) + b + c) ^ 2

/-- Definitional unfolding of `normE2`. -/
theorem normE2_def (a b c : ℕ) :
    normE2 a b c = ((a : ℝ) * b + b * c + c * a) / ((a : ℝ) + b + c) ^ 2 := (rfl)

/-- Normalized third elementary symmetric coordinate `abc / (a + b + c)³`. -/
noncomputable def normE3 (a b c : ℕ) : ℝ :=
  ((a : ℝ) * b * c) / ((a : ℝ) + b + c) ^ 3

/-- Definitional unfolding of `normE3`. -/
theorem normE3_def (a b c : ℕ) :
    normE3 a b c = ((a : ℝ) * b * c) / ((a : ℝ) + b + c) ^ 3 := (rfl)

/-- Nonnegativity of `normE2`. -/
theorem normE2_nonneg (a b c : ℕ) : 0 ≤ normE2 a b c := by rw [normE2_def]; positivity

/-- Upper bound `normE2 a b c ≤ 1`. -/
theorem normE2_le_one (a b c : ℕ) : normE2 a b c ≤ 1 := by
  rw [normE2_def]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  exact div_le_one_of_le₀ (by nlinarith) (by positivity)

/-- Nonnegativity of `normE3`. -/
theorem normE3_nonneg (a b c : ℕ) : 0 ≤ normE3 a b c := by rw [normE3_def]; positivity

/-- Upper bound `normE3 a b c ≤ 1`. -/
theorem normE3_le_one (a b c : ℕ) : normE3 a b c ≤ 1 := by
  rw [normE3_def]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h1 : (a : ℝ) * b * c ≤ ((a : ℝ) + b + c) * ((a : ℝ) + b + c) * ((a : ℝ) + b + c) := by
    gcongr <;> linarith
  exact div_le_one_of_le₀ (by simpa only [pow_three, mul_assoc] using h1) (by positivity)

/-- On the equal-capital diagonal `a = b = c > 0`, `normE2 a a a = 1 / 3`. -/
theorem normE2_diag {a : ℕ} (ha : 0 < a) : normE2 a a a = 1 / 3 := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  rw [normE2_def]; field_simp; ring

/-- On the equal-capital diagonal `a = b = c > 0`, `normE3 a a a = 1 / 27`. -/
theorem normE3_diag {a : ℕ} (ha : 0 < a) : normE3 a a a = 1 / 27 := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  rw [normE3_def]; field_simp; ring

/-- On the boundary `a = 0 ∨ b = 0 ∨ c = 0`, `normE3 a b c = 0`. -/
theorem normE3_eq_zero_of_boundary {a b c : ℕ} (h : a = 0 ∨ b = 0 ∨ c = 0) :
    normE3 a b c = 0 := by rcases h with rfl | rfl | rfl <;> simp [normE3_def]

private noncomputable def avg6 (f : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) : ℝ :=
  (1 / 6 : ℝ) *
    (f (a + 1) (b - 1) c + f (a - 1) (b + 1) c +
     f (a + 1) b (c - 1) + f (a - 1) b (c + 1) +
     f a (b + 1) (c - 1) + f a (b - 1) (c + 1))

private lemma avg6_add (f g : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) :
    avg6 (fun x y z ↦ f x y z + g x y z) a b c = avg6 f a b c + avg6 g a b c := by
  simp only [avg6]; ring

private lemma avg6_const_mul (k : ℝ) (f : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) :
    avg6 (fun x y z ↦ k * f x y z) a b c = k * avg6 f a b c := by
  simp only [avg6]; ring

private lemma normE2_swap23 (a b c : ℕ) : normE2 a c b = normE2 a b c := by
  simp only [normE2_def]; ring_nf
private lemma normE3_swap23 (a b c : ℕ) : normE3 a c b = normE3 a b c := by
  simp only [normE3_def]; ring_nf
private lemma normE2_cycle (a b c : ℕ) : normE2 b c a = normE2 a b c := by
  simp only [normE2_def]; ring_nf
private lemma normE3_cycle (a b c : ℕ) : normE3 b c a = normE3 a b c := by
  simp only [normE3_def]; ring_nf

private lemma normE2_shift_pos {a b c : ℕ} (hb : 0 < b) :
    let M : ℝ := (a : ℝ) + b + c
    normE2 (a + 1) (b - 1) c = normE2 a b c - (1 / M) ^ 2 + (((b : ℝ) - a) / M) * (1 / M) := by
  intro M; have hM : M ≠ 0 := by positivity
  rw [normE2_def, normE2_def, Nat.cast_add, Nat.cast_one, Nat.cast_sub hb, Nat.cast_one,
    show ((a : ℝ) + 1) + ((b : ℝ) - 1) + (c : ℝ) = M by dsimp only [M]; ring]
  dsimp only [M]; field_simp [hM]; ring

private lemma normE2_shift_neg {a b c : ℕ} (ha : 0 < a) :
    let M : ℝ := (a : ℝ) + b + c
    normE2 (a - 1) (b + 1) c =
      normE2 a b c - (1 / M) ^ 2 + (-(((b : ℝ) - a) / M)) * (1 / M) := by
  intro M; have hM : M ≠ 0 := by positivity
  rw [normE2_def, normE2_def, Nat.cast_sub ha, Nat.cast_one, Nat.cast_add, Nat.cast_one,
    show ((a : ℝ) - 1) + ((b : ℝ) + 1) + (c : ℝ) = M by dsimp only [M]; ring]
  dsimp only [M]; field_simp [hM]; ring

private lemma normE3_shift_pos {a b c : ℕ} (hb : 0 < b) :
    let M : ℝ := (a : ℝ) + b + c
    normE3 (a + 1) (b - 1) c =
      normE3 a b c - ((c : ℝ) / M) * (1 / M) ^ 2 +
        (((c : ℝ) / M) * (((b : ℝ) - a) / M)) * (1 / M) := by
  intro M; have hM : M ≠ 0 := by positivity
  rw [normE3_def, normE3_def, Nat.cast_add, Nat.cast_one, Nat.cast_sub hb, Nat.cast_one,
    show ((a : ℝ) + 1) + ((b : ℝ) - 1) + (c : ℝ) = M by dsimp only [M]; ring]
  dsimp only [M]; field_simp [hM]; ring

private lemma normE3_shift_neg {a b c : ℕ} (ha : 0 < a) :
    let M : ℝ := (a : ℝ) + b + c
    normE3 (a - 1) (b + 1) c =
      normE3 a b c - ((c : ℝ) / M) * (1 / M) ^ 2 +
        (-(((c : ℝ) / M) * (((b : ℝ) - a) / M))) * (1 / M) := by
  intro M; have hM : M ≠ 0 := by positivity
  rw [normE3_def, normE3_def, Nat.cast_sub ha, Nat.cast_one, Nat.cast_add, Nat.cast_one,
    show ((a : ℝ) - 1) + ((b : ℝ) + 1) + (c : ℝ) = M by dsimp only [M]; ring]
  dsimp only [M]; field_simp [hM]; ring

private lemma abs_mul_le {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

private lemma abs_pow_le_one {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : |x ^ n| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le a b) le_rfl)

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
  (abs_add_le _ _).trans (add_le_add (abs_add3_le a b c) le_rfl)

private lemma abs_quad_coeff_bound (k : ℕ) {w a b : ℝ} (hw : |w| ≤ 1) (ha : |a| ≤ 1)
    (hb : |b| ≤ 1) :
    |-(k : ℝ) * w ^ (k - 1) * a + ((k : ℝ) * ((k : ℝ) - 1) / 2) * w ^ (k - 2) * b ^ 2| ≤
      (k : ℝ) + (k : ℝ) ^ 2 := by
  have hk2 : |(k : ℝ) * ((k : ℝ) - 1) / 2| ≤ (k : ℝ) ^ 2 := by
    rcases k with _ | k
    · simp
    · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [abs_of_nonneg (by push_cast; nlinarith)]; push_cast; nlinarith
  have t1 : |-(k : ℝ) * w ^ (k - 1) * a| ≤ (k : ℝ) := by
    simpa [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using
      abs_mul_le (abs_mul_le (le_refl |-(k : ℝ)|) (abs_pow_le_one hw (k - 1))) ha
  have t2 : |((k : ℝ) * ((k : ℝ) - 1) / 2) * w ^ (k - 2) * b ^ 2| ≤ (k : ℝ) ^ 2 := by
    simpa using abs_mul_le (abs_mul_le hk2 (abs_pow_le_one hw (k - 2))) (abs_pow_le_one hb 2)
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

private lemma pow_poly_taylor4 (n : ℕ) :
    ∃ (F : ℝ → ℝ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ w a b : ℝ, |w| ≤ 1 → |a| ≤ 1 → |b| ≤ 1 → |F w a b| ≤ C) ∧
      (∀ w a b : ℝ, F w a (-b) = -F w a b) ∧
      ∀ w a b h : ℝ, |w| ≤ 1 → |a| ≤ 1 → |b| ≤ 1 → 0 ≤ h → h ≤ 1 →
        |(w - a * h ^ 2 + b * h) ^ n -
          (w ^ n + ((n : ℝ) * w ^ (n - 1) * b) * h +
            (-(n : ℝ) * w ^ (n - 1) * a +
              ((n : ℝ) * ((n : ℝ) - 1) / 2) * w ^ (n - 2) * b ^ 2) * h ^ 2 +
            F w a b * h ^ 3)| ≤ C * h ^ 4 := by
  induction n with
  | zero =>
      exact ⟨fun _ _ _ ↦ 0, 0, le_rfl, fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
        fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
  | succ n ih =>
      rcases n with _ | _ | m
      · exact ⟨fun _ _ _ ↦ 0, 0, le_rfl, fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
          fun w a b h _ _ _ _ _ ↦ by
            have : (w - a * h ^ 2 + b * h) ^ 1 -
              (w ^ 1 + ((1 : ℕ) : ℝ) * w ^ (1 - 1) * b * h +
                (-((1 : ℕ) : ℝ) * w ^ (1 - 1) * a +
                  ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / 2 * w ^ (1 - 2) * b ^ 2) * h ^ 2 +
                0 * h ^ 3) = 0 := by norm_num; ring
            rw [this]; simp⟩
      · refine ⟨fun _ a b ↦ -2 * a * b, 2, by norm_num, fun _ a b _ ha hb ↦ ?_,
          fun _ _ _ ↦ by ring, fun w a b h _ ha _ hh0 _ ↦ ?_⟩
        · simpa [abs_neg] using
            abs_mul_le (abs_mul_le (le_refl |(-2 : ℝ)|) ha) hb
        · rw [show (w - a * h ^ 2 + b * h) ^ 2 -
            (w ^ 2 + ((2 : ℕ) : ℝ) * w ^ (2 - 1) * b * h +
              (-((2 : ℕ) : ℝ) * w ^ (2 - 1) * a +
                ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / 2 * w ^ (2 - 2) * b ^ 2) * h ^ 2 +
              -2 * a * b * h ^ 3) = a ^ 2 * h ^ 4 by norm_num; ring,
            abs_mul, abs_of_nonneg (pow_nonneg hh0 4)]
          nlinarith [abs_pow_le_one ha 2, pow_nonneg hh0 4]
      · obtain ⟨F, C, hC, hFb, hFodd, hbound⟩ := ih
        let k : ℝ := ((m + 2 : ℕ) : ℝ)
        let Me : ℝ := k + k ^ 2
        let F' : ℝ → ℝ → ℝ → ℝ := fun w a b ↦
          w * F w a b + b * (-k * w ^ (m + 1) * a + (k * (k - 1) / 2) * w ^ m * b ^ 2) -
            a * (k * w ^ (m + 1) * b)
        let C' : ℝ := 5 * C + Me + k
        have hMe_nn : 0 ≤ Me := by dsimp only [Me, k]; positivity
        have hk_nn : 0 ≤ k := Nat.cast_nonneg _
        refine ⟨F', C', by positivity, fun w a b hw ha hb ↦ ?_,
          fun w a b ↦ by dsimp only [F']; rw [hFodd w a b]; ring,
          fun w a b h hw ha hb hh0 hh1 ↦ ?_⟩
        · set E := -k * w ^ (m + 1) * a + (k * (k - 1) / 2) * w ^ m * b ^ 2
          have hEb : |E| ≤ Me := by
            simpa [E, k, Me, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] using
              abs_quad_coeff_bound (m + 2) hw ha hb
          have h1 : |w * F w a b| ≤ C := by simpa using abs_mul_le hw (hFb w a b hw ha hb)
          have h2 : |b * E| ≤ Me := by simpa using abs_mul_le hb hEb
          have h3 : |a * (k * w ^ (m + 1) * b)| ≤ k := by
            have hk' : |k| ≤ k := by rw [abs_of_nonneg hk_nn]
            simpa [mul_assoc] using
              abs_mul_le ha (abs_mul_le (abs_mul_le hk' (abs_pow_le_one hw (m + 1))) hb)
          have hsub := (abs_sub (w * F w a b + b * E) (a * (k * w ^ (m + 1) * b))).trans
            (add_le_add (abs_add_le _ _) le_rfl)
          dsimp only [F', C']; linarith
        · have hstep := hbound w a b h hw ha hb hh0 hh1
          simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hstep
          simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
          set E := -k * w ^ (m + 1) * a + (k * (k - 1) / 2) * w ^ m * b ^ 2
          have hEb : |E| ≤ Me := by
            simpa [E, k, Me, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] using
              abs_quad_coeff_bound (m + 2) hw ha hb
          have hhabs : |h| ≤ 1 := by rwa [abs_of_nonneg hh0]
          have hlin : |w - a * h ^ 2 + b * h| ≤ 3 := by
            have ha2 : |a * h ^ 2| ≤ 1 := by simpa using abs_mul_le ha (abs_pow_le_one hhabs 2)
            have hbh : |b * h| ≤ 1 := by simpa using abs_mul_le hb hhabs
            exact (abs_add_le _ _).trans (by linarith [abs_sub w (a * h ^ 2)])
          set R := (w - a * h ^ 2 + b * h) ^ (m + 2) -
            (w ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * w ^ (m + 1) * b * h +
              E * h ^ 2 + F w a b * h ^ 3)
          rw [show (w - a * h ^ 2 + b * h) ^ (m + 3) -
              (w ^ (m + 3) + ((m + 3 : ℕ) : ℝ) * w ^ (m + 2) * b * h +
                (-((m + 3 : ℕ) : ℝ) * w ^ (m + 2) * a +
                  ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 1) / 2 * w ^ (m + 1) * b ^ 2) * h ^ 2 +
                F' w a b * h ^ 3) =
              (w - a * h ^ 2 + b * h) * R + (b * F w a b - a * E) * h ^ 4 +
                (-a * F w a b * h ^ 5) by dsimp only [R, E, F', k]; push_cast; ring]
          have ht1 : |(w - a * h ^ 2 + b * h) * R| ≤ 3 * C * h ^ 4 := by
            simpa [mul_assoc] using abs_mul_le hlin hstep
          have ht2 : |(b * F w a b - a * E) * h ^ 4| ≤ (C + Me) * h ^ 4 := by
            have hbe : |b * F w a b - a * E| ≤ C + Me :=
              (abs_sub _ _).trans (add_le_add (by simpa using abs_mul_le hb (hFb w a b hw ha hb))
                (by simpa using abs_mul_le ha hEb))
            exact abs_mul_le hbe (le_of_eq (abs_of_nonneg (pow_nonneg hh0 4)))
          have ht3 : |-a * F w a b * h ^ 5| ≤ C * h ^ 4 := by
            have hna : |-a| ≤ 1 := by rwa [abs_neg]
            have h5 : |h ^ 5| ≤ h ^ 4 := by
              rw [abs_of_nonneg (pow_nonneg hh0 5)]
              calc h ^ 5 = h ^ 4 * h := by ring
                _ ≤ h ^ 4 * 1 := by gcongr
                _ = h ^ 4 := mul_one _
            simpa [one_mul] using abs_mul_le (abs_mul_le hna (hFb w a b hw ha hb)) h5
          have htri := abs_add3_le ((w - a * h ^ 2 + b * h) * R)
            ((b * F w a b - a * E) * h ^ 4) (-a * F w a b * h ^ 5)
          have hC' : (5 * C + Me) * h ^ 4 ≤ C' * h ^ 4 := by
            dsimp only [C']; nlinarith [pow_nonneg hh0 4]
          linarith

private lemma pow_poly_taylor4_pair (n : ℕ) :
    ∃ (F : ℝ → ℝ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ w a b : ℝ, |w| ≤ 1 → |a| ≤ 1 → |b| ≤ 1 → |F w a b| ≤ C) ∧
      ∀ w a b h : ℝ, |w| ≤ 1 → |a| ≤ 1 → |b| ≤ 1 → 0 ≤ h → h ≤ 1 →
        let B := (n : ℝ) * w ^ (n - 1) * b
        let E := -(n : ℝ) * w ^ (n - 1) * a +
          ((n : ℝ) * ((n : ℝ) - 1) / 2) * w ^ (n - 2) * b ^ 2
        |(w - a * h ^ 2 + b * h) ^ n - (w ^ n + B * h + E * h ^ 2 + F w a b * h ^ 3)| ≤
          C * h ^ 4 ∧
        |(w - a * h ^ 2 + (-b) * h) ^ n - (w ^ n - B * h + E * h ^ 2 - F w a b * h ^ 3)| ≤
          C * h ^ 4 := by
  obtain ⟨F, C, hC, hFb, hFodd, ht⟩ := pow_poly_taylor4 n
  refine ⟨F, C, hC, hFb, fun w a b h hw ha hb hh0 hh1 ↦ ⟨ht w a b h hw ha hb hh0 hh1, ?_⟩⟩
  have hm := ht w a (-b) h hw ha (by rwa [abs_neg]) hh0 hh1
  rw [hFodd] at hm
  convert hm using 2; ring

private lemma pair_avg_taylor_prod
    {up um vp vm A1 B1 E1 F1 A2 B2 E2 F2 Mb1 Mb2 Me1 Me2 C1 C2 Mv Mp h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hR1p : |up - (A1 + B1 * h + E1 * h ^ 2 + F1 * h ^ 3)| ≤ C1 * h ^ 4)
    (hR1m : |um - (A1 - B1 * h + E1 * h ^ 2 - F1 * h ^ 3)| ≤ C1 * h ^ 4)
    (hR2p : |vp - (A2 + B2 * h + E2 * h ^ 2 + F2 * h ^ 3)| ≤ C2 * h ^ 4)
    (hR2m : |vm - (A2 - B2 * h + E2 * h ^ 2 - F2 * h ^ 3)| ≤ C2 * h ^ 4)
    (hB1 : |B1| ≤ Mb1) (hB2 : |B2| ≤ Mb2) (hE1 : |E1| ≤ Me1) (hE2 : |E2| ≤ Me2)
    (hF1 : |F1| ≤ C1) (hF2 : |F2| ≤ C2) (hvp : |vp| ≤ Mv) (hvm : |vm| ≤ Mv)
    (hPp : |A1 + B1 * h + E1 * h ^ 2 + F1 * h ^ 3| ≤ Mp)
    (hPm : |A1 - B1 * h + E1 * h ^ 2 - F1 * h ^ 3| ≤ Mp) :
    |(1 / 2 : ℝ) * (up * vp + um * vm) -
      (A1 * A2 + (E1 * A2 + B1 * B2 + A1 * E2) * h ^ 2)| ≤
      (Me1 * Me2 + Mb1 * C2 + C1 * Mb2 + C1 * C2 + C1 * Mv + Mp * C2) * h ^ 4 := by
  have hh4 : 0 ≤ h ^ 4 := pow_nonneg hh0 4
  have hh6 : |h ^ 6| ≤ h ^ 4 := by
    rw [abs_of_nonneg (pow_nonneg hh0 6)]
    have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh0 hh1
    calc h ^ 6 = h ^ 4 * h ^ 2 := by ring
      _ ≤ h ^ 4 * 1 := by gcongr
      _ = h ^ 4 := mul_one _
  have h1 : |(E1 * E2 + B1 * F2 + F1 * B2) * h ^ 4| ≤
      (Me1 * Me2 + Mb1 * C2 + C1 * Mb2) * h ^ 4 := by
    rw [abs_mul, abs_of_nonneg hh4]
    have ht := abs_add3_le (E1 * E2) (B1 * F2) (F1 * B2)
    have ha := abs_mul_le hE1 hE2; have hb := abs_mul_le hB1 hF2; have hc := abs_mul_le hF1 hB2
    exact mul_le_mul_of_nonneg_right (by linarith) hh4
  have h2 : |F1 * F2 * h ^ 6| ≤ C1 * C2 * h ^ 4 := abs_mul_le (abs_mul_le hF1 hF2) hh6
  set Pp := A1 + B1 * h + E1 * h ^ 2 + F1 * h ^ 3
  set Pm := A1 - B1 * h + E1 * h ^ 2 - F1 * h ^ 3
  set Qp := A2 + B2 * h + E2 * h ^ 2 + F2 * h ^ 3
  set Qm := A2 - B2 * h + E2 * h ^ 2 - F2 * h ^ 3
  have h3 : |(1 / 2 : ℝ) * ((up - Pp) * vp + Pp * (vp - Qp) + (um - Pm) * vm + Pm * (vm - Qm))| ≤
      (C1 * Mv + Mp * C2) * h ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have ha : |(up - Pp) * vp| ≤ C1 * Mv * h ^ 4 := by
      simpa [mul_right_comm] using abs_mul_le hR1p hvp
    have hb : |Pp * (vp - Qp)| ≤ Mp * C2 * h ^ 4 := by
      simpa [mul_assoc] using abs_mul_le hPp hR2p
    have hc : |(um - Pm) * vm| ≤ C1 * Mv * h ^ 4 := by
      simpa [mul_right_comm] using abs_mul_le hR1m hvm
    have hd : |Pm * (vm - Qm)| ≤ Mp * C2 * h ^ 4 := by
      simpa [mul_assoc] using abs_mul_le hPm hR2m
    linarith [abs_add4_le ((up - Pp) * vp) (Pp * (vp - Qp)) ((um - Pm) * vm) (Pm * (vm - Qm))]
  rw [show (1 / 2 : ℝ) * (up * vp + um * vm) -
        (A1 * A2 + (E1 * A2 + B1 * B2 + A1 * E2) * h ^ 2) =
      (E1 * E2 + B1 * F2 + F1 * B2) * h ^ 4 + F1 * F2 * h ^ 6 +
        (1 / 2 : ℝ) * ((up - Pp) * vp + Pp * (vp - Qp) + (um - Pm) * vm + Pm * (vm - Qm)) by
      dsimp only [Pp, Pm, Qp, Qm]; ring]
  linarith [abs_add3_le ((E1 * E2 + B1 * F2 + F1 * B2) * h ^ 4) (F1 * F2 * h ^ 6)
    ((1 / 2 : ℝ) * ((up - Pp) * vp + Pp * (vp - Qp) + (um - Pm) * vm + Pm * (vm - Qm)))]

private lemma pair_avg_monomial_bound (q r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v x z h : ℝ,
      |u| ≤ 1 → |v| ≤ 1 → |x| ≤ 1 → |z| ≤ 1 → 0 ≤ h → h ≤ 1 →
      |(1 / 2 : ℝ) *
          ((u - h ^ 2 + x * h) ^ q * (v - z * h ^ 2 + (z * x) * h) ^ r +
           (u - h ^ 2 + (-x) * h) ^ q * (v - z * h ^ 2 + (-(z * x)) * h) ^ r) -
        (u ^ q * v ^ r + h ^ 2 *
          (-(q : ℝ) * u ^ (q - 1) * v ^ r - (r : ℝ) * z * u ^ q * v ^ (r - 1) +
            ((q : ℝ) * ((q : ℝ) - 1) / 2) * x ^ 2 * u ^ (q - 2) * v ^ r +
            (q : ℝ) * (r : ℝ) * z * x ^ 2 * u ^ (q - 1) * v ^ (r - 1) +
            ((r : ℝ) * ((r : ℝ) - 1) / 2) * z ^ 2 * x ^ 2 * u ^ q * v ^ (r - 2)))| ≤
        C * h ^ 4 := by
  obtain ⟨Fq, Cq, hCq, hFqb, htq⟩ := pow_poly_taylor4_pair q
  obtain ⟨Fr, Cr, hCr, hFrb, htr⟩ := pow_poly_taylor4_pair r
  let Me1 : ℝ := (q : ℝ) + (q : ℝ) ^ 2
  let Me2 : ℝ := (r : ℝ) + (r : ℝ) ^ 2
  let Mp : ℝ := 1 + (q : ℝ) + Me1 + Cq
  refine ⟨Me1 * Me2 + (q : ℝ) * Cr + Cq * (r : ℝ) + Cq * Cr + Cq * (3 : ℝ) ^ r + Mp * Cr,
    by positivity, fun u v x z h hu hv hx hz hh0 hh1 ↦ ?_⟩
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hzx : |z * x| ≤ 1 := by simpa using abs_mul_le hz hx
  have hhabs : |h| ≤ 1 := by rwa [abs_of_nonneg hh0]
  obtain ⟨hR1p, hR1m⟩ := htq u 1 x h hu h1 hx hh0 hh1
  obtain ⟨hR2p, hR2m⟩ := htr v z (z * x) h hv hz hzx hh0 hh1
  rw [one_mul] at hR1p hR1m
  have hB1 : |(q : ℝ) * u ^ (q - 1) * x| ≤ (q : ℝ) := by
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] using
      abs_mul_le (abs_mul_le (le_refl |(q : ℝ)|) (abs_pow_le_one hu (q - 1))) hx
  have hB2 : |(r : ℝ) * v ^ (r - 1) * (z * x)| ≤ (r : ℝ) := by
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)] using
      abs_mul_le (abs_mul_le (le_refl |(r : ℝ)|) (abs_pow_le_one hv (r - 1))) hzx
  have hE1 := abs_quad_coeff_bound q hu h1 hx
  have hE2 := abs_quad_coeff_bound r hv hz hzx
  have hvpow : ∀ s : ℝ, |s| ≤ 1 → |(v - z * h ^ 2 + s * h) ^ r| ≤ (3 : ℝ) ^ r := fun s hs ↦ by
    rw [abs_pow]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ r
    have hzh : |z * h ^ 2| ≤ 1 := by simpa using abs_mul_le hz (abs_pow_le_one hhabs 2)
    have hsh : |s * h| ≤ 1 := by simpa using abs_mul_le hs hhabs
    exact (abs_add_le _ _).trans (by linarith [abs_sub v (z * h ^ 2)])
  set B1 := (q : ℝ) * u ^ (q - 1) * x
  set E1 := -(q : ℝ) * u ^ (q - 1) * 1 + ((q : ℝ) * ((q : ℝ) - 1) / 2) * u ^ (q - 2) * x ^ 2
  set F1 := Fq u 1 x
  have hPbound : ∀ sg : ℝ, |sg| = 1 →
      |u ^ q + sg * (B1 * h) + E1 * h ^ 2 + sg * (F1 * h ^ 3)| ≤ Mp := fun sg hsg ↦ by
    have ha := abs_pow_le_one hu q
    have hb : |sg * (B1 * h)| ≤ (q : ℝ) := by
      simpa [hsg] using abs_mul_le (le_of_eq hsg) (abs_mul_le hB1 hhabs)
    have hc : |E1 * h ^ 2| ≤ Me1 := by simpa using abs_mul_le hE1 (abs_pow_le_one hhabs 2)
    have hd : |sg * (F1 * h ^ 3)| ≤ Cq := by
      simpa [hsg] using abs_mul_le (le_of_eq hsg)
        (abs_mul_le (hFqb u 1 x hu h1 hx) (abs_pow_le_one hhabs 3))
    have ht := abs_add4_le (u ^ q) (sg * (B1 * h)) (E1 * h ^ 2) (sg * (F1 * h ^ 3))
    dsimp only [Mp]; linarith
  have hPp : |u ^ q + B1 * h + E1 * h ^ 2 + F1 * h ^ 3| ≤ Mp := by
    simpa using hPbound 1 (by norm_num)
  have hPm : |u ^ q - B1 * h + E1 * h ^ 2 - F1 * h ^ 3| ≤ Mp := by
    convert hPbound (-1) (by norm_num) using 2; ring
  have hprod := pair_avg_taylor_prod hh0 hh1 hR1p hR1m hR2p hR2m hB1 hB2 hE1 hE2
    (hFqb u 1 x hu h1 hx) (hFrb v z (z * x) hv hz hzx)
    (hvpow (z * x) hzx) (hvpow (-(z * x)) (by rwa [abs_neg])) hPp hPm
  convert hprod using 2; dsimp only [B1, E1]; ring

private lemma monomial_laplacian_sum_id (q r : ℕ) (u v M x1 z1 x2 z2 x3 z3 : ℝ)
    (hM : M ≠ 0) (hz : z1 + z2 + z3 = 1) (hx2 : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 2 * (1 - 3 * u))
    (hzx2 : z1 * x1 ^ 2 + z2 * x2 ^ 2 + z3 * x3 ^ 2 = u - 9 * v)
    (hz2x2 : z1 ^ 2 * x1 ^ 2 + z2 ^ 2 * x2 ^ 2 + z3 ^ 2 * x3 ^ 2 = 2 * (u ^ 2 - 3 * v)) :
    let T := fun x z : ℝ ↦
      u ^ q * v ^ r + (1 / M) ^ 2 *
        (-(q : ℝ) * u ^ (q - 1) * v ^ r - (r : ℝ) * z * u ^ q * v ^ (r - 1) +
          ((q : ℝ) * ((q : ℝ) - 1) / 2) * x ^ 2 * u ^ (q - 2) * v ^ r +
          (q : ℝ) * (r : ℝ) * z * x ^ 2 * u ^ (q - 1) * v ^ (r - 1) +
          ((r : ℝ) * ((r : ℝ) - 1) / 2) * z ^ 2 * x ^ 2 * u ^ q * v ^ (r - 2))
    u ^ q * v ^ r - (1 / 3 : ℝ) * (T x1 z1 + T x2 z2 + T x3 z3) =
      ((q : ℝ) * u ^ (q - 1) * v ^ r + ((r : ℝ) / 3) * u ^ q * v ^ (r - 1) -
        ((q : ℝ) * ((q : ℝ) - 1) / 3) * (1 - 3 * u) * u ^ (q - 2) * v ^ r -
        ((q : ℝ) * (r : ℝ) / 3) * (u - 9 * v) * u ^ (q - 1) * v ^ (r - 1) -
        ((r : ℝ) * ((r : ℝ) - 1) / 3) * (u ^ 2 - 3 * v) * u ^ q * v ^ (r - 2)) / M ^ 2 := by
  dsimp only; field_simp [hM]
  linear_combination
    (2 * (r : ℝ) * u ^ q * v ^ (r - 1)) * hz -
    ((q : ℝ) * ((q : ℝ) - 1) * u ^ (q - 2) * v ^ r) * hx2 -
    (2 * (q : ℝ) * (r : ℝ) * u ^ (q - 1) * v ^ (r - 1)) * hzx2 -
    ((r : ℝ) * ((r : ℝ) - 1) * u ^ q * v ^ (r - 2)) * hz2x2

private lemma monomial_discrete_laplacian_bound (q r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      |(normE2 a b c ^ q * normE3 a b c ^ r -
          avg6 (fun x y z ↦ normE2 x y z ^ q * normE3 x y z ^ r) a b c) -
        evalE23 (lapTermE23 q r 1) (normE2 a b c) (normE3 a b c) / ((a : ℝ) + b + c) ^ 2| ≤
      K / ((a : ℝ) + b + c) ^ 4 := by
  obtain ⟨C, hC, hpair⟩ := pair_avg_monomial_bound q r
  refine ⟨C, hC, fun a b c ha hb hc ↦ ?_⟩
  set M : ℝ := (a : ℝ) + b + c
  have hMpos : 0 < M := by positivity
  have hMne : M ≠ 0 := hMpos.ne'
  have hMge1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) c]
  have hh0 : 0 ≤ 1 / M := by positivity
  have hh1 : 1 / M ≤ 1 := div_le_one_of_le₀ hMge1 hMpos.le
  set u : ℝ := normE2 a b c; set v : ℝ := normE3 a b c
  have hu : |u| ≤ 1 := by rw [abs_of_nonneg (normE2_nonneg a b c)]; exact normE2_le_one a b c
  have hv : |v| ≤ 1 := by rw [abs_of_nonneg (normE3_nonneg a b c)]; exact normE3_le_one a b c
  set x1 : ℝ := ((b : ℝ) - a) / M; set z1 : ℝ := (c : ℝ) / M
  set x2 : ℝ := ((c : ℝ) - a) / M; set z2 : ℝ := (b : ℝ) / M
  set x3 : ℝ := ((c : ℝ) - b) / M; set z3 : ℝ := (a : ℝ) / M
  have hsub_le : ∀ p s t : ℕ, (p : ℝ) + s + t = M → |((s : ℝ) - p) / M| ≤ 1 := fun p s t h ↦ by
    rw [abs_div, abs_of_pos hMpos]
    exact div_le_one_of_le₀ (abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) t],
      by linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) t]⟩) hMpos.le
  have hdiv_le : ∀ p s t : ℕ, (p : ℝ) + s + t = M → |(t : ℝ) / M| ≤ 1 := fun p s t h ↦ by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) s])
      hMpos.le
  have hp1 := hpair u v x1 z1 (1 / M) hu hv (hsub_le a b c rfl) (hdiv_le a b c rfl) hh0 hh1
  have hp2 := hpair u v x2 z2 (1 / M) hu hv (hsub_le a c b (by dsimp only [M]; ring))
    (hdiv_le a c b (by dsimp only [M]; ring)) hh0 hh1
  have hp3 := hpair u v x3 z3 (1 / M) hu hv (hsub_le b c a (by dsimp only [M]; ring))
    (hdiv_le b c a (by dsimp only [M]; ring)) hh0 hh1
  have hM2 : (a : ℝ) + c + b = M := by dsimp only [M]; ring
  have hM3 : (b : ℝ) + c + a = M := by dsimp only [M]; ring
  let P := fun x z : ℝ ↦
    (1 / 2 : ℝ) * ((u - (1 / M) ^ 2 + x * (1 / M)) ^ q *
        (v - z * (1 / M) ^ 2 + (z * x) * (1 / M)) ^ r +
      (u - (1 / M) ^ 2 + (-x) * (1 / M)) ^ q *
        (v - z * (1 / M) ^ 2 + (-(z * x)) * (1 / M)) ^ r)
  let T := fun x z : ℝ ↦
    u ^ q * v ^ r + (1 / M) ^ 2 *
      (-(q : ℝ) * u ^ (q - 1) * v ^ r - (r : ℝ) * z * u ^ q * v ^ (r - 1) +
        ((q : ℝ) * ((q : ℝ) - 1) / 2) * x ^ 2 * u ^ (q - 2) * v ^ r +
        (q : ℝ) * (r : ℝ) * z * x ^ 2 * u ^ (q - 1) * v ^ (r - 1) +
        ((r : ℝ) * ((r : ℝ) - 1) / 2) * z ^ 2 * x ^ 2 * u ^ q * v ^ (r - 2))
  have havg : avg6 (fun x y z ↦ normE2 x y z ^ q * normE3 x y z ^ r) a b c =
      (1 / 3 : ℝ) * (P x1 z1 + P x2 z2 + P x3 z3) := by
    simp only [avg6, P]
    rw [normE2_shift_pos hb, normE2_shift_neg ha, normE3_shift_pos hb, normE3_shift_neg ha,
      ← normE2_swap23 (a + 1), normE2_shift_pos hc, normE2_swap23,
      ← normE2_swap23 (a - 1), normE2_shift_neg ha, normE2_swap23,
      ← normE3_swap23 (a + 1), normE3_shift_pos hc, normE3_swap23,
      ← normE3_swap23 (a - 1), normE3_shift_neg ha, normE3_swap23,
      ← normE2_cycle a (b + 1), normE2_shift_pos hc, normE2_cycle,
      ← normE2_cycle a (b - 1), normE2_shift_neg hb, normE2_cycle,
      ← normE3_cycle a (b + 1), normE3_shift_pos hc, normE3_cycle,
      ← normE3_cycle a (b - 1), normE3_shift_neg hb, normE3_cycle, hM2, hM3,
      normE2_cycle, normE3_cycle]
    dsimp only [M, u, v, x1, z1, x2, z2, x3, z3]; ring
  have hTsum := monomial_laplacian_sum_id q r u v M x1 z1 x2 z2 x3 z3 hMne
    (by dsimp only [z1, z2, z3, M]; field_simp [hMne]; ring)
    (by dsimp only [x1, x2, x3, u, normE2, M]; field_simp [hMne]; ring)
    (by dsimp only [x1, x2, x3, z1, z2, z3, u, v, normE2, normE3, M]; field_simp [hMne]; ring)
    (by dsimp only [x1, x2, x3, z1, z2, z3, u, v, normE2, normE3, M]; field_simp [hMne]; ring)
  dsimp only at hTsum
  rw [havg, evalE23_lapTermE23]
  simp only [Rat.cast_one, one_mul]
  rw [← hTsum, show (u ^ q * v ^ r - (1 / 3 : ℝ) * (P x1 z1 + P x2 z2 + P x3 z3)) -
        (u ^ q * v ^ r - (1 / 3 : ℝ) * (T x1 z1 + T x2 z2 + T x3 z3)) =
      (-(1 / 3 : ℝ)) * ((P x1 z1 - T x1 z1) + (P x2 z2 - T x2 z2) + (P x3 z3 - T x3 z3)) by ring,
    abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hh4 : C * (1 / M) ^ 4 = C / M ^ 4 := by field_simp [hMne]
  have h1 : |P x1 z1 - T x1 z1| ≤ C * (1 / M) ^ 4 := hp1
  have h2 : |P x2 z2 - T x2 z2| ≤ C * (1 / M) ^ 4 := hp2
  have h3 : |P x3 z3 - T x3 z3| ≤ C * (1 / M) ^ 4 := hp3
  linarith [abs_add3_le (P x1 z1 - T x1 z1) (P x2 z2 - T x2 z2) (P x3 z3 - T x3 z3)]

private lemma evalE23_discrete_laplacian_bound_avg6 (p : E23Poly) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      |(evalE23 p (normE2 a b c) (normE3 a b c) -
          avg6 (fun x y z ↦ evalE23 p (normE2 x y z) (normE3 x y z)) a b c) -
        evalE23 (lapE23 p) (normE2 a b c) (normE3 a b c) / ((a : ℝ) + b + c) ^ 2| ≤
      K / ((a : ℝ) + b + c) ^ 4 := by
  induction p with
  | nil => exact ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp [avg6]⟩
  | cons t rest ih =>
      rcases t with ⟨⟨q, r⟩, c⟩
      obtain ⟨Km, hKm, hmon⟩ := monomial_discrete_laplacian_bound q r
      obtain ⟨Kr, hKr, hrest⟩ := ih
      refine ⟨|(c : ℝ)| * Km + Kr, by positivity, fun a b c' ha hb hc ↦ ?_⟩
      have hlap_scale : evalE23 (lapTermE23 q r c) (normE2 a b c') (normE3 a b c') =
          (c : ℝ) * evalE23 (lapTermE23 q r 1) (normE2 a b c') (normE3 a b c') := by
        rw [evalE23_lapTermE23, evalE23_lapTermE23]; simp
      have havg : avg6 (fun x y z ↦ evalE23 (((q, r), c) :: rest) (normE2 x y z) (normE3 x y z))
          a b c' =
          (c : ℝ) * avg6 (fun x y z ↦ normE2 x y z ^ q * normE3 x y z ^ r) a b c' +
            avg6 (fun x y z ↦ evalE23 rest (normE2 x y z) (normE3 x y z)) a b c' := by
        simp only [evalE23_cons, mul_assoc, avg6_add, avg6_const_mul]
      rw [havg, evalE23_cons, lapE23_cons, evalE23_append, hlap_scale]
      have hm := hmon a b c' ha hb hc
      have hr := hrest a b c' ha hb hc
      set dm := (normE2 a b c' ^ q * normE3 a b c' ^ r -
          avg6 (fun x y z ↦ normE2 x y z ^ q * normE3 x y z ^ r) a b c') -
        evalE23 (lapTermE23 q r 1) (normE2 a b c') (normE3 a b c') / ((a : ℝ) + b + c') ^ 2
      set dr := (evalE23 rest (normE2 a b c') (normE3 a b c') -
          avg6 (fun x y z ↦ evalE23 rest (normE2 x y z) (normE3 x y z)) a b c') -
        evalE23 (lapE23 rest) (normE2 a b c') (normE3 a b c') / ((a : ℝ) + b + c') ^ 2
      rw [show ((c : ℝ) * normE2 a b c' ^ q * normE3 a b c' ^ r +
            evalE23 rest (normE2 a b c') (normE3 a b c') -
            ((c : ℝ) * avg6 (fun x y z ↦ normE2 x y z ^ q * normE3 x y z ^ r) a b c' +
              avg6 (fun x y z ↦ evalE23 rest (normE2 x y z) (normE3 x y z)) a b c')) -
          ((c : ℝ) * evalE23 (lapTermE23 q r 1) (normE2 a b c') (normE3 a b c') +
            evalE23 (lapE23 rest) (normE2 a b c') (normE3 a b c')) / ((a : ℝ) + b + c') ^ 2 =
          (c : ℝ) * dm + dr by dsimp only [dm, dr]; ring]
      calc |(c : ℝ) * dm + dr| ≤ |(c : ℝ)| * (Km / ((a : ℝ) + b + c') ^ 4) +
            Kr / ((a : ℝ) + b + c') ^ 4 :=
            (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; gcongr) hr)
        _ = (|(c : ℝ)| * Km + Kr) / ((a : ℝ) + b + c') ^ 4 := by ring

/-- **Universal discrete-to-continuous six-neighbor Laplacian defect bound**: for any sparse
`(e₂, e₃)` polynomial `p`, the six-neighbor discrete Laplacian of `p(normE2, normE3)` agrees with
`lapE23(p)(normE2, normE3) / (a + b + c)²` up to `O((a + b + c)⁻⁴)` uniformly on the interior
`0 < a, 0 < b, 0 < c`. -/
theorem evalE23_discrete_laplacian_bound (p : E23Poly) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      |(evalE23 p (normE2 a b c) (normE3 a b c) -
        (1 / 6 : ℝ) *
          (evalE23 p (normE2 (a + 1) (b - 1) c) (normE3 (a + 1) (b - 1) c) +
           evalE23 p (normE2 (a - 1) (b + 1) c) (normE3 (a - 1) (b + 1) c) +
           evalE23 p (normE2 (a + 1) b (c - 1)) (normE3 (a + 1) b (c - 1)) +
           evalE23 p (normE2 (a - 1) b (c + 1)) (normE3 (a - 1) b (c + 1)) +
           evalE23 p (normE2 a (b + 1) (c - 1)) (normE3 a (b + 1) (c - 1)) +
           evalE23 p (normE2 a (b - 1) (c + 1)) (normE3 a (b - 1) (c + 1)))) -
        evalE23 (lapE23 p) (normE2 a b c) (normE3 a b c) / ((a : ℝ) + b + c) ^ 2| ≤
      K / ((a : ℝ) + b + c) ^ 4 :=
  evalE23_discrete_laplacian_bound_avg6 p

/-- **Six-neighbor averaging deviation bound**: for any sparse `(e₂, e₃)` polynomial `p`, the
six-neighbor average of `p(normE2, normE3)` agrees with `p(normE2, normE3)` up to
`O((a + b + c)⁻²)` uniformly on the interior `0 < a, 0 < b, 0 < c`. -/
theorem evalE23_discrete_avg_sub_bound (p : E23Poly) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      |((1 / 6 : ℝ) *
          (evalE23 p (normE2 (a + 1) (b - 1) c) (normE3 (a + 1) (b - 1) c) +
           evalE23 p (normE2 (a - 1) (b + 1) c) (normE3 (a - 1) (b + 1) c) +
           evalE23 p (normE2 (a + 1) b (c - 1)) (normE3 (a + 1) b (c - 1)) +
           evalE23 p (normE2 (a - 1) b (c + 1)) (normE3 (a - 1) b (c + 1)) +
           evalE23 p (normE2 a (b + 1) (c - 1)) (normE3 a (b + 1) (c - 1)) +
           evalE23 p (normE2 a (b - 1) (c + 1)) (normE3 a (b - 1) (c + 1)))) -
        evalE23 p (normE2 a b c) (normE3 a b c)| ≤
      K / ((a : ℝ) + b + c) ^ 2 := by
  obtain ⟨K1, hK1, hlap⟩ := evalE23_discrete_laplacian_bound_avg6 p
  obtain ⟨B, hB, hbound⟩ := evalE23_bound_unit (lapE23 p)
  refine ⟨K1 + B, by positivity, fun a b c ha hb hc ↦ ?_⟩
  set M : ℝ := (a : ℝ) + b + c
  have hMge1 : 1 ≤ M := by
    linarith [show (1 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha,
      Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) c]
  have hdiv : K1 / M ^ 4 ≤ K1 / M ^ 2 := div_le_div_of_nonneg_left hK1 (by positivity)
    (by nlinarith [show 1 ≤ M ^ 2 by nlinarith, show M ^ 4 = M ^ 2 * M ^ 2 by ring])
  have hlapB : |evalE23 (lapE23 p) (normE2 a b c) (normE3 a b c) / M ^ 2| ≤ B / M ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < M ^ 2)]
    refine div_le_div_of_nonneg_right (hbound _ _ ?_ ?_) (by positivity)
    · rw [abs_of_nonneg (normE2_nonneg a b c)]; exact normE2_le_one a b c
    · rw [abs_of_nonneg (normE3_nonneg a b c)]; exact normE3_le_one a b c
  change |avg6 (fun x y z ↦ evalE23 p (normE2 x y z) (normE3 x y z)) a b c -
    evalE23 p (normE2 a b c) (normE3 a b c)| ≤ _
  rw [abs_sub_comm]
  set D := evalE23 p (normE2 a b c) (normE3 a b c) -
    avg6 (fun x y z ↦ evalE23 p (normE2 x y z) (normE3 x y z)) a b c
  have htri := abs_add_le (D - evalE23 (lapE23 p) (normE2 a b c) (normE3 a b c) / M ^ 2)
    (evalE23 (lapE23 p) (normE2 a b c) (normE3 a b c) / M ^ 2)
  rw [sub_add_cancel] at htri
  have h1 := hlap a b c ha hb hc
  calc |D| ≤ K1 / M ^ 4 + B / M ^ 2 := by linarith
    _ ≤ K1 / M ^ 2 + B / M ^ 2 := add_le_add hdiv le_rfl
    _ = (K1 + B) / M ^ 2 := by ring

end DiscreteToContinuous

/-! ### Balanced pure-integer verifier and continuous Poisson certificates `H₀, ..., H₁₅` -/

section LeadPolyCertificates

private abbrev E23IntPoly : Type := List ((ℕ × ℕ) × ℤ)

private def scaleIntPoly (d : ℕ) (p : E23IntPoly) : E23Poly :=
  p.map fun t ↦ (t.1, (t.2 : ℚ) / (d : ℚ))

private noncomputable def evalIntE23 (p : E23IntPoly) (u v : ℝ) : ℝ :=
  (p.map fun t ↦ (t.2 : ℝ) * u ^ t.1.1 * v ^ t.1.2).sum

private lemma evalIntE23_nil (u v : ℝ) : evalIntE23 [] u v = 0 := (rfl)

private lemma evalIntE23_cons (t : (ℕ × ℕ) × ℤ) (p : E23IntPoly) (u v : ℝ) :
    evalIntE23 (t :: p) u v = (t.2 : ℝ) * u ^ t.1.1 * v ^ t.1.2 + evalIntE23 p u v := by
  simp only [evalIntE23, List.map_cons, List.sum_cons]

private lemma evalIntE23_append (p q : E23IntPoly) (u v : ℝ) :
    evalIntE23 (p ++ q) u v = evalIntE23 p u v + evalIntE23 q u v := by
  simp only [evalIntE23, List.map_append, List.sum_append]

private lemma evalE23_scaleIntPoly (d : ℕ) (p : E23IntPoly) (u v : ℝ) :
    evalE23 (scaleIntPoly d p) u v = evalIntE23 p u v / (d : ℝ) := by
  induction p with
  | nil => simp [scaleIntPoly, evalIntE23_nil]
  | cons t rest ih =>
      rw [scaleIntPoly, List.map_cons, evalE23_cons, evalIntE23_cons]
      have ih' : evalE23 (rest.map fun s ↦ (s.1, (s.2 : ℚ) / (d : ℚ))) u v =
          evalIntE23 rest u v / (d : ℝ) := ih
      rw [ih']; push_cast; ring

private def lapTermIntE23 (q r : ℕ) (c : ℤ) : E23IntPoly :=
  (if 1 ≤ q then [((q - 1, r), 3 * c * (q : ℤ))] else []) ++
  (if 1 ≤ r then [((q, r - 1), c * (r : ℤ))] else []) ++
  (if 2 ≤ q then
    [((q - 2, r), -c * (q : ℤ) * ((q : ℤ) - 1)),
     ((q - 1, r), 3 * c * (q : ℤ) * ((q : ℤ) - 1))]
   else []) ++
  (if 1 ≤ q ∧ 1 ≤ r then
    [((q, r - 1), -c * (q : ℤ) * (r : ℤ)),
     ((q - 1, r), 9 * c * (q : ℤ) * (r : ℤ))]
   else []) ++
  (if 2 ≤ r then
    [((q + 2, r - 2), -c * (r : ℤ) * ((r : ℤ) - 1)),
     ((q, r - 1), 3 * c * (r : ℤ) * ((r : ℤ) - 1))]
   else [])

private lemma evalInt_ite1 (P : Prop) [Decidable P] (k : ℕ × ℕ) (a : ℤ) (b : ℚ) (u v : ℝ)
    (h : (a : ℝ) = 3 * (b : ℝ)) :
    evalIntE23 (if P then [(k, a)] else []) u v =
      3 * evalE23 (if P then [(k, b)] else []) u v := by
  split_ifs <;> simp [evalIntE23_cons, evalIntE23_nil, h]; ring

private lemma evalInt_ite2 (P : Prop) [Decidable P] (k1 k2 : ℕ × ℕ) (a1 a2 : ℤ) (b1 b2 : ℚ)
    (u v : ℝ) (h1 : (a1 : ℝ) = 3 * (b1 : ℝ)) (h2 : (a2 : ℝ) = 3 * (b2 : ℝ)) :
    evalIntE23 (if P then [(k1, a1), (k2, a2)] else []) u v =
      3 * evalE23 (if P then [(k1, b1), (k2, b2)] else []) u v := by
  split_ifs <;> simp [evalIntE23_cons, evalIntE23_nil, h1, h2]; ring

private lemma evalIntE23_lapTermIntE23_eq (q r : ℕ) (c : ℤ) (u v : ℝ) :
    evalIntE23 (lapTermIntE23 q r c) u v = 3 * evalE23 (lapTermE23 q r (c : ℚ)) u v := by
  simp only [lapTermIntE23, lapTermE23, evalIntE23_append, evalE23_append]
  rw [evalInt_ite1 _ _ _ ((c : ℚ) * (q : ℚ)) u v (by push_cast; ring),
    evalInt_ite1 _ _ _ ((c : ℚ) * (r : ℚ) / 3) u v (by push_cast; ring),
    evalInt_ite2 _ _ _ _ _ (-(c : ℚ) * (q : ℚ) * ((q : ℚ) - 1) / 3)
      ((c : ℚ) * (q : ℚ) * ((q : ℚ) - 1)) u v (by push_cast; ring) (by push_cast; ring),
    evalInt_ite2 _ _ _ _ _ (-(c : ℚ) * (q : ℚ) * (r : ℚ) / 3)
      (3 * (c : ℚ) * (q : ℚ) * (r : ℚ)) u v (by push_cast; ring) (by push_cast; ring),
    evalInt_ite2 _ _ _ _ _ (-(c : ℚ) * (r : ℚ) * ((r : ℚ) - 1) / 3)
      ((c : ℚ) * (r : ℚ) * ((r : ℚ) - 1)) u v (by push_cast; ring) (by push_cast; ring)]
  ring

private def lexLt (a b : ℕ × ℕ) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

private def mergeCons (k1 : ℕ × ℕ) (c1 : ℤ) (p : E23IntPoly)
    (recP : E23IntPoly → E23IntPoly) : E23IntPoly → E23IntPoly
  | [] => (k1, c1) :: p
  | (k2, c2) :: q =>
      if k1 == k2 then
        let s := c1 + c2
        if s == 0 then recP q else (k1, s) :: recP q
      else if lexLt k1 k2 then (k1, c1) :: recP ((k2, c2) :: q)
      else (k2, c2) :: mergeCons k1 c1 p recP q

private def mergeInt : E23IntPoly → E23IntPoly → E23IntPoly
  | [], q => q
  | (k1, c1) :: p, q => mergeCons k1 c1 p (mergeInt p) q

private lemma evalIntE23_mergeCons (k1 : ℕ × ℕ) (c1 : ℤ) (p : E23IntPoly)
    (recP : E23IntPoly → E23IntPoly) (u v : ℝ)
    (hrec : ∀ q, evalIntE23 (recP q) u v = evalIntE23 p u v + evalIntE23 q u v)
    (q : E23IntPoly) :
    evalIntE23 (mergeCons k1 c1 p recP q) u v =
      evalIntE23 ((k1, c1) :: p) u v + evalIntE23 q u v := by
  induction q with
  | nil => simp [mergeCons, evalIntE23_nil]
  | cons t q ih =>
      rcases t with ⟨k2, c2⟩; dsimp only [mergeCons]
      split_ifs with hk hs
      · have hk' : k1 = k2 := beq_iff_eq.mp hk
        have hs' : c1 + c2 = 0 := beq_iff_eq.mp hs
        subst hk'; have hsum : (c1 : ℝ) + (c2 : ℝ) = 0 := by exact_mod_cast hs'
        rw [hrec q, evalIntE23_cons, evalIntE23_cons]
        linear_combination (u ^ k1.1 * v ^ k1.2) * (-hsum)
      · have hk' : k1 = k2 := beq_iff_eq.mp hk
        subst hk'; simp only [evalIntE23_cons, hrec q]; push_cast; ring
      · simp only [evalIntE23_cons, hrec]; ring
      · simp only [evalIntE23_cons, ih]; ring

private lemma evalIntE23_mergeInt (p q : E23IntPoly) (u v : ℝ) :
    evalIntE23 (mergeInt p q) u v = evalIntE23 p u v + evalIntE23 q u v := by
  induction p generalizing q with
  | nil => simp [mergeInt, evalIntE23_nil]
  | cons t p ih => rcases t with ⟨k1, c1⟩; exact evalIntE23_mergeCons k1 c1 p (mergeInt p) u v ih q

private def sortSmallInt : E23IntPoly → E23IntPoly
  | [] => []
  | (k, c) :: rest => if c == 0 then sortSmallInt rest else mergeInt [(k, c)] (sortSmallInt rest)

private lemma evalIntE23_sortSmallInt (p : E23IntPoly) (u v : ℝ) :
    evalIntE23 (sortSmallInt p) u v = evalIntE23 p u v := by
  induction p with
  | nil => rfl
  | cons t rest ih =>
      rcases t with ⟨k, c⟩; dsimp only [sortSmallInt]
      split_ifs with hc
      · rw [ih, evalIntE23_cons]; simp [beq_iff_eq.mp hc]
      · rw [evalIntE23_mergeInt, ih, evalIntE23_cons, evalIntE23_cons, evalIntE23_nil, add_zero]

private def pairReduce {α : Type*} (op : α → α → α) : List α → List α
  | x :: y :: rest => op x y :: pairReduce op rest
  | l => l

private def treeFold {α : Type*} (z : α) (op : α → α → α) : ℕ → List α → α
  | 0, l => l.foldl op z
  | _ + 1, [] => z
  | _ + 1, [x] => x
  | k + 1, l => treeFold z op k (pairReduce op l)

private lemma hom_pairReduce {α M : Type*} [AddCommMonoid M] (φ : α → M) (op : α → α → α)
    (hop : ∀ x y, φ (op x y) = φ x + φ y) : ∀ l : List α,
    ((pairReduce op l).map φ).sum = (l.map φ).sum
  | [] => by simp [pairReduce]
  | [_] => by simp [pairReduce]
  | x :: y :: rest => by
      simp only [pairReduce, List.map_cons, List.sum_cons, hop, hom_pairReduce φ op hop rest,
        add_assoc]

private lemma hom_foldl {α M : Type*} [AddCommMonoid M] (φ : α → M) (op : α → α → α)
    (hop : ∀ x y, φ (op x y) = φ x + φ y) (l : List α) (acc : α) :
    φ (l.foldl op acc) = φ acc + (l.map φ).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x rest ih => rw [List.foldl_cons, ih, hop, List.map_cons, List.sum_cons, add_assoc]

private lemma hom_treeFold {α M : Type*} [AddCommMonoid M] (φ : α → M) (z : α) (op : α → α → α)
    (hz : φ z = 0) (hop : ∀ x y, φ (op x y) = φ x + φ y) (k : ℕ) (l : List α) :
    φ (treeFold z op k l) = (l.map φ).sum := by
  induction k generalizing l with
  | zero => rw [treeFold, hom_foldl φ op hop, hz, zero_add]
  | succ k ih =>
      cases l with
      | nil => simp [treeFold, hz]
      | cons x rest =>
          cases rest with
          | nil => simp [treeFold]
          | cons y rest' => simp only [treeFold]; rw [ih, hom_pairReduce φ op hop]

private def checkLapInt (dCurr dPrev : ℕ) (p q : E23IntPoly) : Bool :=
  (treeFold [] mergeInt 8
    ((q.map fun t ↦ (t.1, -(3 * (dCurr : ℤ)) * t.2)) ::
      (p.map fun t ↦ sortSmallInt (lapTermIntE23 t.1.1 t.1.2 ((dPrev : ℤ) * t.2))))).isEmpty

private lemma evalE23_lap_eq_of_checkLapInt {dCurr dPrev : ℕ} {p q : E23IntPoly}
    (hd1 : dCurr ≠ 0) (hd2 : dPrev ≠ 0) (h : checkLapInt dCurr dPrev p q = true) (u v : ℝ) :
    evalE23 (lapE23 (scaleIntPoly dCurr p)) u v = evalE23 (scaleIntPoly dPrev q) u v := by
  have hnil := List.isEmpty_iff.mp h
  have hsum := hom_treeFold (fun r ↦ evalIntE23 r u v) [] mergeInt (evalIntE23_nil u v)
    (fun r s ↦ evalIntE23_mergeInt r s u v) 8
    ((q.map fun t ↦ (t.1, -(3 * (dCurr : ℤ)) * t.2)) ::
      (p.map fun t ↦ sortSmallInt (lapTermIntE23 t.1.1 t.1.2 ((dPrev : ℤ) * t.2))))
  rw [hnil, evalIntE23_nil, List.map_cons, List.sum_cons, List.map_map] at hsum
  have hq : evalIntE23 (q.map fun t ↦ (t.1, -(3 * (dCurr : ℤ)) * t.2)) u v =
      -(3 * (dCurr : ℝ)) * evalIntE23 q u v := by
    clear h hnil hsum
    induction q with
    | nil => simp [evalIntE23_nil]
    | cons t rest ih => rw [List.map_cons, evalIntE23_cons, evalIntE23_cons, ih]; push_cast; ring
  have hp : (p.map (fun t ↦ evalIntE23
      (sortSmallInt (lapTermIntE23 t.1.1 t.1.2 ((dPrev : ℤ) * t.2))) u v)).sum =
      3 * (dCurr : ℝ) * (dPrev : ℝ) * evalE23 (lapE23 (scaleIntPoly dCurr p)) u v := by
    clear h hnil hsum hq
    induction p with
    | nil => simp [scaleIntPoly]
    | cons t rest ih =>
        rw [List.map_cons, List.sum_cons, ih]
        rw [show scaleIntPoly dCurr (t :: rest) =
          (t.1, (t.2 : ℚ) / (dCurr : ℚ)) :: scaleIntPoly dCurr rest from rfl]
        rw [lapE23_cons, evalE23_append, evalIntE23_sortSmallInt, evalIntE23_lapTermIntE23_eq,
          evalE23_lapTermE23, evalE23_lapTermE23]
        have hd1' : (dCurr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd1
        push_cast; field_simp [hd1']
  have h0 : 0 = -(3 * (dCurr : ℝ)) * evalIntE23 q u v +
      3 * (dCurr : ℝ) * (dPrev : ℝ) * evalE23 (lapE23 (scaleIntPoly dCurr p)) u v := by
    simpa only [Function.comp_def, hq, hp] using hsum
  rw [evalE23_scaleIntPoly]
  have h1 : (dCurr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd1
  have h2 : (dPrev : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd2
  field_simp [h1, h2]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) h1)
  linear_combination -h0

private def evalDiagInt (m : ℕ) (p : E23IntPoly) : ℤ :=
  treeFold 0 (· + ·) 8 (p.map fun t ↦ t.2 * (3 : ℤ) ^ (m - (t.1.1 + 3 * t.1.2)))

private def degLe (m : ℕ) (p : E23IntPoly) : Bool :=
  p.all fun t ↦ decide (t.1.1 + 3 * t.1.2 ≤ m)

private lemma evalE23Q_scaleIntPoly_diag {m d : ℕ} {p : E23IntPoly} (hm : degLe m p = true) :
    evalE23Q (scaleIntPoly d p) (1 / 3) (1 / 27) =
      (evalDiagInt m p : ℚ) / ((d : ℚ) * (3 : ℚ) ^ m) := by
  have hdiag : evalDiagInt m p =
      (p.map fun t ↦ t.2 * (3 : ℤ) ^ (m - (t.1.1 + 3 * t.1.2))).sum := by
    simpa [evalDiagInt] using
      hom_treeFold (id : ℤ → ℤ) 0 (· + ·) rfl (fun _ _ ↦ rfl) 8
        (p.map fun t ↦ t.2 * (3 : ℤ) ^ (m - (t.1.1 + 3 * t.1.2)))
  rw [hdiag]; clear hdiag
  induction p with
  | nil => simp [scaleIntPoly]
  | cons t rest ih =>
      rw [degLe, List.all_cons, Bool.and_eq_true] at hm
      have hpow : (3 : ℚ) ^ (t.1.1 + 3 * t.1.2) * (3 : ℚ) ^ (m - (t.1.1 + 3 * t.1.2)) =
          (3 : ℚ) ^ m := by rw [← pow_add, Nat.add_sub_of_le (of_decide_eq_true hm.1)]
      have hterm : ((t.2 : ℚ) / (d : ℚ)) * (1 / 3 : ℚ) ^ t.1.1 * (1 / 27 : ℚ) ^ t.1.2 =
          ((t.2 * (3 : ℤ) ^ (m - (t.1.1 + 3 * t.1.2)) : ℤ) : ℚ) / ((d : ℚ) * (3 : ℚ) ^ m) := by
        have h27 : (1 / 27 : ℚ) ^ t.1.2 = (1 / 3 : ℚ) ^ (3 * t.1.2) := by rw [pow_mul]; norm_num
        rw [h27, mul_assoc, ← pow_add, one_div_pow, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
          ← hpow]
        have h3ne : (3 : ℚ) ^ (t.1.1 + 3 * t.1.2) ≠ 0 := by positivity
        have h3ne' : (3 : ℚ) ^ (m - (t.1.1 + 3 * t.1.2)) ≠ 0 := by positivity
        by_cases hd0 : (d : ℚ) = 0
        · simp [hd0]
        · field_simp [hd0, h3ne, h3ne']
      rw [scaleIntPoly, List.map_cons, evalE23Q_cons, List.map_cons, List.sum_cons, Int.cast_add,
        add_div, ← hterm]
      congr 1; exact ih hm.2

private def leadIntPoly0 : E23IntPoly := [((0, 0), 1)]
private def leadIntPoly1 : E23IntPoly := [((0, 1), 3)]
private def leadIntPoly2 : E23IntPoly := [((1, 1), 3)]
private def leadIntPoly3 : E23IntPoly := [
  ((0, 2), -3), ((1, 1), 3), ((2, 1), 6)]
private def leadIntPoly4 : E23IntPoly := [
  ((0, 2), -6), ((0, 3), -3), ((1, 1), 6), ((1, 2), -9), ((2, 1), 12), ((3, 1), 9)]
private def leadIntPoly5 : E23IntPoly := [
  ((0, 2), -9), ((0, 3), -3), ((1, 1), 9), ((1, 2), -15), ((1, 3), -6), ((2, 1), 18),
  ((2, 2), -9), ((3, 1), 15), ((4, 1), 6)]
private def leadIntPoly6 : E23IntPoly := [
  ((0, 2), -30), ((0, 3), -9), ((0, 4), 3), ((1, 1), 30), ((1, 2), -51), ((1, 3), -18),
  ((2, 1), 60), ((2, 2), -36), ((2, 3), -12), ((3, 1), 51), ((3, 2), -12), ((4, 1), 24),
  ((5, 1), 6)]
private def leadIntPoly7 : E23IntPoly := [
  ((0, 2), -2073), ((0, 3), -606), ((0, 4), 240), ((0, 5), 18), ((1, 1), 2073), ((1, 2), -3540),
  ((1, 3), -1197), ((1, 4), 180), ((2, 1), 4146), ((2, 2), -2583), ((2, 3), -870),
  ((3, 1), 3540), ((3, 2), -1050), ((3, 3), -300), ((4, 1), 1722), ((4, 2), -225),
  ((5, 1), 525), ((6, 1), 90)]
private def leadIntPoly8 : E23IntPoly := [
  ((0, 2), -1260), ((0, 3), -366), ((0, 4), 150), ((0, 5), 9), ((1, 1), 1260), ((1, 2), -2154),
  ((1, 3), -720), ((1, 4), 135), ((1, 5), 9), ((2, 1), 2520), ((2, 2), -1584), ((2, 3), -528),
  ((2, 4), 45), ((3, 1), 2154), ((3, 2), -672), ((3, 3), -210), ((4, 1), 1056), ((4, 2), -180),
  ((4, 3), -45), ((5, 1), 336), ((5, 2), -27), ((6, 1), 72), ((7, 1), 9)]
private def leadIntPoly9 : E23IntPoly := [
  ((0, 2), -32553), ((0, 3), -9441), ((0, 4), 3900), ((0, 5), 213), ((0, 6), -15),
  ((1, 1), 32553), ((1, 2), -55665), ((1, 3), -18552), ((1, 4), 3645), ((1, 5), 225),
  ((2, 1), 65106), ((2, 2), -41013), ((2, 3), -13620), ((2, 4), 1500), ((2, 5), 90),
  ((3, 1), 55665), ((3, 2), -17580), ((3, 3), -5550), ((3, 4), 300), ((4, 1), 27342),
  ((4, 2), -4950), ((4, 3), -1425), ((5, 1), 8790), ((5, 2), -945), ((5, 3), -210),
  ((6, 1), 1980), ((6, 2), -105), ((7, 1), 315), ((8, 1), 30)]
private def leadIntPoly10 : E23IntPoly := [
  ((0, 2), -1316010), ((0, 3), -381519), ((0, 4), 157905), ((0, 5), 8391), ((0, 6), -756),
  ((0, 7), -18), ((1, 1), 1316010), ((1, 2), -2250501), ((1, 3), -749490), ((1, 4), 148905),
  ((1, 5), 8757), ((1, 6), -378), ((2, 1), 2632020), ((2, 2), -1658916), ((2, 3), -550332),
  ((2, 4), 64155), ((2, 5), 3906), ((3, 1), 2250501), ((3, 2), -712908), ((3, 3), -225390),
  ((3, 4), 16170), ((3, 5), 882), ((4, 1), 1105944), ((4, 2), -203220), ((4, 3), -59955),
  ((4, 4), 2205), ((5, 1), 356454), ((5, 2), -41013), ((5, 3), -10878), ((6, 1), 81288),
  ((6, 2), -5880), ((6, 3), -1176), ((7, 1), 13671), ((7, 2), -504), ((8, 1), 1680),
  ((9, 1), 126)]
private def leadIntPoly11 : E23IntPoly := [
  ((0, 2), -11000493), ((0, 3), -3188796), ((0, 4), 1320420), ((0, 5), 69663), ((0, 6), -6615),
  ((0, 7), -135), ((1, 1), 11000493), ((1, 2), -18812190), ((1, 3), -6263907),
  ((1, 4), 1247895), ((1, 5), 72270), ((1, 6), -4095), ((1, 7), -90), ((2, 1), 22000986),
  ((2, 2), -13868703), ((2, 3), -4599570), ((2, 4), 543675), ((2, 5), 32445), ((2, 6), -945),
  ((3, 1), 18812190), ((3, 2), -5963790), ((3, 3), -1885950), ((3, 4), 144375), ((3, 5), 8505),
  ((4, 1), 9245802), ((4, 2), -1705275), ((4, 3), -505725), ((4, 4), 25200), ((4, 5), 1260),
  ((5, 1), 2981895), ((5, 2), -348975), ((5, 3), -95865), ((5, 4), 2520), ((6, 1), 682110),
  ((6, 2), -53130), ((6, 3), -13020), ((7, 1), 116325), ((7, 2), -5940), ((7, 3), -1080),
  ((8, 1), 15180), ((8, 2), -405), ((9, 1), 1485), ((10, 1), 90)]
private def leadIntPoly12 : E23IntPoly := [
  ((0, 2), -153812340), ((0, 3), -44585658), ((0, 4), 18464250), ((0, 5), 972357),
  ((0, 6), -93492), ((0, 7), -1746), ((0, 8), 45), ((1, 1), 153812340), ((1, 2), -263039022),
  ((1, 3), -87580200), ((1, 4), 17459595), ((1, 5), 1006929), ((1, 6), -60606), ((1, 7), -1260),
  ((2, 1), 307624680), ((2, 2), -193923072), ((2, 3), -64310304), ((2, 4), 7627785),
  ((2, 5), 451692), ((2, 6), -17640), ((2, 7), -360), ((3, 1), 263039022), ((3, 2), -83403696),
  ((3, 3), -26376330), ((3, 4), 2051940), ((3, 5), 120834), ((3, 6), -2520),
  ((4, 1), 129282048), ((4, 2), -23866740), ((4, 3), -7086585), ((4, 4), 379260),
  ((4, 5), 21420), ((5, 1), 41701848), ((5, 2), -4901391), ((5, 3), -1357356), ((5, 4), 49140),
  ((5, 5), 2268), ((6, 1), 9546696), ((6, 2), -757680), ((6, 3), -193872), ((6, 4), 3780),
  ((7, 1), 1633797), ((7, 2), -90288), ((7, 3), -20520), ((8, 1), 216480), ((8, 2), -8100),
  ((8, 3), -1350), ((9, 1), 22572), ((9, 2), -450), ((10, 1), 1800), ((11, 1), 90)]
private def leadIntPoly13 : E23IntPoly := [
  ((0, 2), -10636384095), ((0, 3), -3083155065), ((0, 4), 1276863912), ((0, 5), 67210686),
  ((0, 6), -6482112), ((0, 7), -117648), ((0, 8), 4032), ((0, 9), 42), ((1, 1), 10636384095),
  ((1, 2), -18189613125), ((1, 3), -6056255142), ((1, 4), 1207552680), ((1, 5), 69566679),
  ((1, 6), -4248972), ((1, 7), -83790), ((1, 8), 1512), ((2, 1), 21272768190),
  ((2, 2), -13410221895), ((2, 3), -4447125720), ((2, 4), 527923305), ((2, 5), 31191615),
  ((2, 6), -1302714), ((2, 7), -26964), ((3, 1), 18189613125), ((3, 2), -5767785576),
  ((3, 3), -1824075840), ((3, 4), 142477335), ((3, 5), 8370180), ((3, 6), -238140),
  ((3, 7), -4536), ((4, 1), 8940147930), ((4, 2), -1650824820), ((4, 3), -490310730),
  ((4, 4), 26715780), ((4, 5), 1530270), ((4, 6), -23814), ((5, 1), 2883892788),
  ((5, 2), -339321528), ((5, 3), -94153059), ((5, 4), 3680586), ((5, 5), 198450),
  ((6, 1), 660329928), ((6, 2), -52657605), ((6, 3), -13613964), ((6, 4), 370440),
  ((6, 5), 15876), ((7, 1), 113107176), ((7, 2), -6378372), ((7, 3), -1523340), ((7, 4), 22680),
  ((8, 1), 15045030), ((8, 2), -611793), ((8, 3), -129465), ((9, 1), 1594593), ((9, 2), -45045),
  ((9, 3), -6930), ((10, 1), 135954), ((10, 2), -2079), ((11, 1), 9009), ((12, 1), 378)]
private def leadIntPoly14 : E23IntPoly := [
  ((0, 2), -3233072934), ((0, 3), -937165293), ((0, 4), 388122327), ((0, 5), 20427354),
  ((0, 6), -1971606), ((0, 7), -35505), ((0, 8), 1296), ((0, 9), 12), ((1, 1), 3233072934),
  ((1, 2), -5528980575), ((1, 3), -1840875858), ((1, 4), 367066566), ((1, 5), 21140778),
  ((1, 6), -1295931), ((1, 7), -25092), ((1, 8), 612), ((1, 9), 6), ((2, 1), 6466145868),
  ((2, 2), -4076227044), ((2, 3), -1351760940), ((2, 4), 160503570), ((2, 5), 9477468),
  ((2, 6), -402444), ((2, 7), -8100), ((2, 8), 108), ((3, 1), 5528980575),
  ((3, 2), -1753217676), ((3, 3), -554460660), ((3, 4), 43352400), ((3, 5), 2544633),
  ((3, 6), -77868), ((3, 7), -1584), ((4, 1), 2717484696), ((4, 2), -501820920),
  ((4, 3), -149056290), ((4, 4), 8158605), ((4, 5), 468090), ((4, 6), -10080), ((4, 7), -180),
  ((5, 1), 876608838), ((5, 2), -103170510), ((5, 3), -28640976), ((5, 4), 1141686),
  ((5, 5), 63126), ((5, 6), -756), ((6, 1), 200728368), ((6, 2), -16026192), ((6, 3), -4153968),
  ((6, 4), 122598), ((6, 5), 6300), ((7, 1), 34390170), ((7, 2), -1949376), ((7, 3), -471276),
  ((7, 4), 9900), ((7, 5), 396), ((8, 1), 4578912), ((8, 2), -190242), ((8, 3), -42525),
  ((8, 4), 495), ((9, 1), 487344), ((9, 2), -15015), ((9, 3), -2970), ((10, 1), 42276),
  ((10, 2), -924), ((10, 3), -132), ((11, 1), 3003), ((11, 2), -36), ((12, 1), 168),
  ((13, 1), 6)]
private def leadIntPoly15 : E23IntPoly := [
  ((0, 2), -71248383087), ((0, 3), -20652638454), ((0, 4), 8553202776), ((0, 5), 450152520),
  ((0, 6), -43456014), ((0, 7), -780978), ((0, 8), 28944), ((0, 9), 246), ((0, 10), -3),
  ((1, 1), 71248383087), ((1, 2), -121844127720), ((1, 3), -40568011959), ((1, 4), 8089257330),
  ((1, 5), 465859380), ((1, 6), -28583100), ((1, 7), -550575), ((1, 8), 14382), ((1, 9), 135),
  ((2, 1), 142496766174), ((2, 2), -89829318537), ((2, 3), -29789221410), ((2, 4), 3537262590),
  ((2, 5), 208837458), ((2, 6), -8904777), ((2, 7), -177228), ((2, 8), 3240), ((2, 9), 30),
  ((3, 1), 121844127720), ((3, 2), -38636400798), ((3, 3), -12218892120), ((3, 4), 955617990),
  ((3, 5), 56077476), ((3, 6), -1747620), ((3, 7), -35208), ((3, 8), 360),
  ((4, 1), 59886212358), ((4, 2), -11058974235), ((4, 3), -3284914890), ((4, 4), 180005280),
  ((4, 5), 10329480), ((4, 6), -240408), ((4, 7), -4770), ((5, 1), 19318200399),
  ((5, 2), -2273766174), ((5, 3), -631291626), ((5, 4), 25289628), ((5, 5), 1405026),
  ((5, 6), -23562), ((5, 7), -396), ((6, 1), 4423589694), ((6, 2), -353286780),
  ((6, 3), -91629720), ((6, 4), 2761290), ((6, 5), 146790), ((6, 6), -1386),
  ((7, 1), 757922058), ((7, 2), -43018248), ((7, 3), -10431720), ((7, 4), 238590),
  ((7, 5), 11682), ((8, 1), 100939080), ((8, 2), -4216914), ((8, 3), -955620), ((8, 4), 15840),
  ((8, 5), 594), ((9, 1), 10754562), ((9, 2), -338910), ((9, 3), -71115), ((9, 4), 660),
  ((10, 1), 937092), ((10, 2), -22407), ((10, 3), -4158), ((11, 1), 67782), ((11, 2), -1170),
  ((11, 3), -156), ((12, 1), 4074), ((12, 2), -39), ((13, 1), 195), ((14, 1), 6)]

private def leadIntPoly : ℕ → E23IntPoly
  | 0 => leadIntPoly0 | 1 => leadIntPoly1 | 2 => leadIntPoly2 | 3 => leadIntPoly3
  | 4 => leadIntPoly4 | 5 => leadIntPoly5 | 6 => leadIntPoly6 | 7 => leadIntPoly7
  | 8 => leadIntPoly8 | 9 => leadIntPoly9 | 10 => leadIntPoly10 | 11 => leadIntPoly11
  | 12 => leadIntPoly12 | 13 => leadIntPoly13 | 14 => leadIntPoly14 | 15 => leadIntPoly15
  | _ => []

private def leadDen : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 4 | 3 => 80 | 4 => 2240 | 5 => 44800 | 6 => 1971200
  | 7 => 1793792000 | 8 => 14350336000 | 9 => 4879114240000 | 10 => 2595688775680000
  | 11 => 285525765324800000 | 12 => 52536740819763200000
  | 13 => 47808434145984512000000 | 14 => 191233736583938048000000
  | 15 => 55457783609342033920000000 | _ => 1

/-- Exact continuous `(e₂, e₃)` Poisson polynomial `H_i(u, v)` for `0 ≤ i ≤ 15` (and `[]` for
`i > 15`), satisfying `L_e23(H_i) = H_{i - 1}` and `v ∣ H_i` for `1 ≤ i ≤ 15`. -/
def threePlayerLeadPoly : ℕ → E23Poly
  | 0 => [((0, 0), 1)]
  | i => if i ≤ 15 then scaleIntPoly (leadDen i) (leadIntPoly i) else []

/-- Zeroth continuous Poisson polynomial `H₀(u, v) = 1`. -/
theorem threePlayerLeadPoly_zero : threePlayerLeadPoly 0 = [((0, 0), 1)] := (rfl)

private lemma divE3_scaleIntPoly (d : ℕ) (p : E23IntPoly) :
    divE3 (scaleIntPoly d p) = p.all fun t ↦ decide (0 < t.1.2) := by
  simp only [divE3, scaleIntPoly, List.all_map]; rfl

private def divE3IntOk : Bool :=
  (List.range 15).all fun k ↦ (leadIntPoly (k + 1)).all fun t ↦ decide (0 < t.1.2)

private lemma divE3IntOk_true : divE3IntOk = true := by decide

/-- Every certificate `H_i` for `1 ≤ i ≤ 15` is divisible by `v = e₃ / e₁³` and hence vanishes on
the boundary `a = 0 ∨ b = 0 ∨ c = 0`. -/
theorem threePlayerLeadPoly_divE3 {i : ℕ} (h1 : 1 ≤ i) (h15 : i ≤ 15) :
    divE3 (threePlayerLeadPoly i) = true := by
  have hall := List.all_eq_true.mp divE3IntOk_true (i - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h1] at hall
  rcases i with _ | i
  · omega
  · simp only [threePlayerLeadPoly, h15, ↓reduceIte, divE3_scaleIntPoly]; exact hall

private def lapOk (i : ℕ) : Bool :=
  decide (leadDen i ≠ 0) && decide (leadDen (i - 1) ≠ 0) &&
    checkLapInt (leadDen i) (leadDen (i - 1)) (leadIntPoly i) (leadIntPoly (i - 1))

private lemma lapOk_1 : lapOk 1 = true := by decide
private lemma lapOk_2 : lapOk 2 = true := by decide
private lemma lapOk_3 : lapOk 3 = true := by decide
private lemma lapOk_4 : lapOk 4 = true := by decide
private lemma lapOk_5 : lapOk 5 = true := by decide
private lemma lapOk_6 : lapOk 6 = true := by decide
private lemma lapOk_7 : lapOk 7 = true := by decide
private lemma lapOk_8 : lapOk 8 = true := by decide
private lemma lapOk_9 : lapOk 9 = true := by decide
private lemma lapOk_10 : lapOk 10 = true := by decide
private lemma lapOk_11 : lapOk 11 = true := by decide
private lemma lapOk_12 : lapOk 12 = true := by decide
private lemma lapOk_13 : lapOk 13 = true := by decide
private lemma lapOk_14 : lapOk 14 = true := by decide
private lemma lapOk_15 : lapOk 15 = true := by decide

private lemma lapOk_all {i : ℕ} (h1 : 1 ≤ i) (h15 : i ≤ 15) : lapOk i = true := by
  interval_cases i <;> [exact lapOk_1; exact lapOk_2; exact lapOk_3; exact lapOk_4; exact lapOk_5;
    exact lapOk_6; exact lapOk_7; exact lapOk_8; exact lapOk_9; exact lapOk_10; exact lapOk_11;
    exact lapOk_12; exact lapOk_13; exact lapOk_14; exact lapOk_15]

private lemma evalE23_threePlayerLeadPoly_eq_scale {i : ℕ} (hi : i ≤ 15) (u v : ℝ) :
    evalE23 (threePlayerLeadPoly i) u v =
      evalE23 (scaleIntPoly (leadDen i) (leadIntPoly i)) u v := by
  rcases i with _ | i
  · simp [threePlayerLeadPoly, scaleIntPoly, leadDen, leadIntPoly, leadIntPoly0]
  · simp [threePlayerLeadPoly, hi]

/-- **Exact continuous Poisson PDE verification**: for every `1 ≤ i ≤ 15` and all `(u, v) ∈ ℝ²`,
`L_e23(H_i)(u, v) = H_{i - 1}(u, v)`. -/
theorem threePlayerLeadPoly_lap_eq {i : ℕ} (h1 : 1 ≤ i) (h15 : i ≤ 15) (u v : ℝ) :
    evalE23 (lapE23 (threePlayerLeadPoly i)) u v = evalE23 (threePlayerLeadPoly (i - 1)) u v := by
  have hpoly : threePlayerLeadPoly i = scaleIntPoly (leadDen i) (leadIntPoly i) := by
    rcases i with _ | i
    · omega
    · simp [threePlayerLeadPoly, h15]
  rw [hpoly, evalE23_threePlayerLeadPoly_eq_scale (by omega : i - 1 ≤ 15)]
  have hok := lapOk_all h1 h15
  simp only [lapOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact evalE23_lap_eq_of_checkLapInt hok.1.1 hok.1.2 hok.2 u v

/-- Equal-capital limiting binomial-moment rational coefficient `9^i * H_i(1 / 3, 1 / 27)`. -/
def threePlayerLeadDiagQ (i : ℕ) : ℚ :=
  (9 : ℚ) ^ i * evalE23Q (threePlayerLeadPoly i) (1 / 3) (1 / 27)

/-- Definitional unfolding of `threePlayerLeadDiagQ`. -/
theorem threePlayerLeadDiagQ_def (i : ℕ) :
    threePlayerLeadDiagQ i = (9 : ℚ) ^ i * evalE23Q (threePlayerLeadPoly i) (1 / 3) (1 / 27) :=
  (rfl)

/-- On the equal-capital diagonal `a = b = c > 0`, `(3a)^(2i) * H_i(normE2, normE3)` equals
`threePlayerLeadDiagQ i * a^(2i)`. -/
theorem evalE23_threePlayerLeadPoly_diag (i : ℕ) {a : ℕ} (ha : 0 < a) :
    ((a : ℝ) + a + a) ^ (2 * i) *
      evalE23 (threePlayerLeadPoly i) (normE2 a a a) (normE3 a a a) =
    (threePlayerLeadDiagQ i : ℝ) * (a : ℝ) ^ (2 * i) := by
  rw [normE2_diag ha, normE3_diag ha, threePlayerLeadDiagQ_def,
    show (1 / 3 : ℝ) = ((1 / 3 : ℚ) : ℝ) by norm_num,
    show (1 / 27 : ℝ) = ((1 / 27 : ℚ) : ℝ) by norm_num, evalE23_ratCast]
  push_cast
  have h3a : ((a : ℝ) + a + a) ^ (2 * i) = (9 : ℝ) ^ i * (a : ℝ) ^ (2 * i) := by
    rw [show (a : ℝ) + a + a = 3 * (a : ℝ) by ring, mul_pow, pow_mul]; norm_num
  rw [h3a]; ring

private def diagOk (i a b : ℕ) : Bool :=
  decide (1 ≤ i) && decide (i ≤ 15) && decide (leadDen i ≠ 0) && decide (b ≠ 0) &&
    degLe (2 * i + 1) (leadIntPoly i) &&
    decide (evalDiagInt (2 * i + 1) (leadIntPoly i) * (b : ℤ) =
      (a : ℤ) * (3 * (leadDen i : ℤ)))

private lemma threePlayerLeadDiagQ_of_ok {i a b : ℕ} (h : diagOk i a b = true) :
    threePlayerLeadDiagQ i = (a : ℚ) / (b : ℚ) := by
  simp only [diagOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h15⟩, hd⟩, hb⟩, hdeg⟩, heq⟩ := h
  have hpoly : threePlayerLeadPoly i = scaleIntPoly (leadDen i) (leadIntPoly i) := by
    rcases i with _ | i
    · omega
    · simp [threePlayerLeadPoly, h15]
  rw [threePlayerLeadDiagQ_def, hpoly, evalE23Q_scaleIntPoly_diag hdeg]
  have h9 : (9 : ℚ) ^ i = (3 : ℚ) ^ (2 * i) := by rw [pow_mul]; norm_num
  have h3pow : (3 : ℚ) ^ (2 * i + 1) = (3 : ℚ) ^ (2 * i) * 3 := pow_succ (3 : ℚ) (2 * i)
  have hd0 : (leadDen i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have h3ne : (3 : ℚ) ^ (2 * i) ≠ 0 := by positivity
  have heqQ : (evalDiagInt (2 * i + 1) (leadIntPoly i) : ℚ) * (b : ℚ) =
      (a : ℚ) * (3 * (leadDen i : ℚ)) := by exact_mod_cast heq
  rw [h9, h3pow]; field_simp [hd0, hb0, h3ne]; linarith

/-- Exact equal-capital diagonal coefficient for `i = 0`. -/
theorem threePlayerLeadDiagQ_0 : threePlayerLeadDiagQ 0 = 1 := by
  simp [threePlayerLeadDiagQ_def, threePlayerLeadPoly]

/-- Exact equal-capital diagonal coefficient for `i = 1`. -/
theorem threePlayerLeadDiagQ_1 : threePlayerLeadDiagQ 1 = 1 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 1) (a := 1) (b := 1) (by decide)

/-- Exact equal-capital diagonal coefficient for `i = 2`. -/
theorem threePlayerLeadDiagQ_2 : threePlayerLeadDiagQ 2 = 3 / 4 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 2) (a := 3) (b := 4) (by decide)

/-- Exact equal-capital diagonal coefficient for `i = 3`. -/
theorem threePlayerLeadDiagQ_3 : threePlayerLeadDiagQ 3 = 21 / 40 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 3) (a := 21) (b := 40) (by decide)

/-- Exact equal-capital diagonal coefficient for `i = 4`. -/
theorem threePlayerLeadDiagQ_4 : threePlayerLeadDiagQ 4 = 809 / 2240 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 4) (a := 809) (b := 2240) (by decide)

/-- Exact equal-capital diagonal coefficient for `i = 5`. -/
theorem threePlayerLeadDiagQ_5 : threePlayerLeadDiagQ 5 = 5541 / 22400 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 5) (a := 5541) (b := 22400) (by decide)

/-- Exact equal-capital diagonal coefficient for `i = 6`. -/
theorem threePlayerLeadDiagQ_6 : threePlayerLeadDiagQ 6 = 23829 / 140800 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 6) (a := 23829) (b := 140800) (by decide)

/-- Exact equal-capital diagonal coefficient for `i = 7`. -/
theorem threePlayerLeadDiagQ_7 : threePlayerLeadDiagQ 7 = 20764383 / 179379200 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 7) (a := 20764383) (b := 179379200) (by decide)

/-- Exact equal-capital diagonal coefficient for `i = 8`. -/
theorem threePlayerLeadDiagQ_8 : threePlayerLeadDiagQ 8 = 1136116809 / 14350336000 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 8) (a := 1136116809) (b := 14350336000) (by decide)

/-- Exact equal-capital diagonal coefficient for `i = 9`. -/
theorem threePlayerLeadDiagQ_9 : threePlayerLeadDiagQ 9 = 3774073683 / 69701632000 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 9) (a := 3774073683) (b := 69701632000) (by decide)

/-- Exact equal-capital diagonal coefficient for `i = 10`. -/
theorem threePlayerLeadDiagQ_10 :
    threePlayerLeadDiagQ 10 = 6865887138009 / 185406341120000 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 10) (a := 6865887138009) (b := 185406341120000)
    (by decide)

/-- Exact equal-capital diagonal coefficient for `i = 11`. -/
theorem threePlayerLeadDiagQ_11 :
    threePlayerLeadDiagQ 11 = 723138632749503 / 28552576532480000 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 11) (a := 723138632749503) (b := 28552576532480000)
    (by decide)

/-- Exact equal-capital diagonal coefficient for `i = 12`. -/
theorem threePlayerLeadDiagQ_12 :
    threePlayerLeadDiagQ 12 = 1000004745033099 / 57732682219520000 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 12) (a := 1000004745033099) (b := 57732682219520000)
    (by decide)

/-- Exact equal-capital diagonal coefficient for `i = 13`. -/
theorem threePlayerLeadDiagQ_13 :
    threePlayerLeadDiagQ 13 = 40453941942593304589 / 3414888153284608000000 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 13) (a := 40453941942593304589)
    (b := 3414888153284608000000) (by decide)

/-- Exact equal-capital diagonal coefficient for `i = 14`. -/
theorem threePlayerLeadDiagQ_14 :
    threePlayerLeadDiagQ 14 = 774681006366419115603 / 95616868291969024000000 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 14) (a := 774681006366419115603)
    (b := 95616868291969024000000) (by decide)

/-- Exact equal-capital diagonal coefficient for `i = 15`. -/
theorem threePlayerLeadDiagQ_15 :
    threePlayerLeadDiagQ 15 = 21949614340503106664163 / 3961270257810145280000000 := by
  simpa using threePlayerLeadDiagQ_of_ok (i := 15) (a := 21949614340503106664163)
    (b := 3961270257810145280000000) (by decide)

end LeadPolyCertificates

end Papers.arxiv_2309_08762

end
