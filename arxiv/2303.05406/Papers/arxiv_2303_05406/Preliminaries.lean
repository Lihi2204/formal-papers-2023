module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horaţiu Cheval, Laurenţiu Leuştean, "Linear
   rates of asymptotic regularity for Halpern-type iterations", arXiv:2303.05406 (v3),
   https://arxiv.org/abs/2303.05406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.FirmlyNonexpansive

/-!
# Preliminaries and Iteration Definitions (`arXiv:2303.05406`)

This module recalls the Section 1 Sabach--Shtern recurrence lemma
and Section 2 $W$-hyperbolic metric identities (`\eqref{dxlambday}`,
`\eqref{prop:arbitrary-w-ineq}`) of Cheval and Leuștean (`arXiv:2303.05406v3`), and defines the
Halpern (`halpernSeq`), sequential averaging (`samSeq`), and alternative iterative (`altIterSeq`)
sequences together with the shared parameter-bound and rate-extraction lemmas used by both SAM and
the alternative iterative method.

## Main declarations

- **Section 1 & 2 recalls**: `sabachShtern_le`, `wHyperbolic_dist_left`, `wHyperbolic_dist_right`,
  `wHyperbolic_dist_hetero`.
- **Iterations**: `halpernSeq`, `halpernSeq_def`, `halpernSeq_zero`, `halpernSeq_succ`; `samSeq`,
  `samSeq_def`, `samSeq_zero`, `samSeq_succ`, `samSeq_const_eq_halpernSeq`; `altIterSeq`,
  `altIterSeq_def`, `altIterSeq_zero`, `altIterSeq_succ`.
- **Shared SAM/AIM bounds**: `samSeq_param_mem_Icc`, `samParam_sabach_shtern_div`,
  `samParam_apply_le_div`, `rates_of_sam_hyperbolic_bounds`.
-/

public section

namespace Papers.arxiv_2303_05406

open Set Metric Metric.WHyperbolicSpace

/-! ### 1. Section 1 & Section 2 Recalls -/

section Recalls

/-- Section 1, Lemma 1.1: Sabach--Shtern linear-rate recurrence
lemma for sequences of reals satisfying `s (n + 1) ≤ (1 - γ * a (n + 1)) * s n + (a n - a (n + 1))
* c n` with `a n = N / (γ * (n + J))`. -/
theorem sabachShtern_le {L J N γ : ℝ} (hL : 0 ≤ L) (hN : 2 ≤ N) (hNJ : N ≤ J)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {a c s : ℕ → ℝ}
    (ha : ∀ n, a n = N / (γ * ((n : ℝ) + J))) (hc : ∀ n, c n ≤ L) (hs₀ : s 0 ≤ L)
    (hs_rec : ∀ n, s (n + 1) ≤ (1 - γ * a (n + 1)) * s n + (a n - a (n + 1)) * c n) (n : ℕ) :
    s n ≤ J * L / (γ * ((n : ℝ) + J)) :=
  sabach_shtern_le_of_eq hL hN hNJ hγ₀ hγ₁ ha hc hs₀ hs_rec n

variable {X : Type*} [PseudoMetricSpace X]

/-- Section 2, Proposition 2.1 (`\eqref{dxlambday}`, first identity):
`dist x (W x y t) = t * dist x y` for `t ∈ [0, 1]`. -/
theorem wHyperbolic_dist_left (W : WHyperbolicSpace X) (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (W x y t) = t * dist x y :=
  W.dist_source_apply x y ht

/-- Section 2, Proposition 2.1 (`\eqref{dxlambday}`, second identity):
`dist y (W x y t) = (1 - t) * dist x y` for `t ∈ [0, 1]`. -/
theorem wHyperbolic_dist_right (W : WHyperbolicSpace X) (x y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist y (W x y t) = (1 - t) * dist x y := by
  rw [dist_comm, W.dist_apply_target x y ht]

/-- Section 2, Proposition 2.1 (`\eqref{prop:arbitrary-w-ineq}`): heterogeneous convex combination
distance bound in a $W$-hyperbolic space. -/
theorem wHyperbolic_dist_hetero (W : WHyperbolicSpace X) {x y z w : X} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (W x z s) (W y w t) ≤ (1 - s) * dist x y + s * dist z w + |s - t| * dist y w :=
  W.dist_conical_hetero hs ht

end Recalls

/-! ### 2. Iteration Definitions -/

section Iterations

variable {X : Type*} [PseudoMetricSpace X]

/-- The Halpern iteration `x 0 = x`, `x (n + 1) = W u (T (x n)) (α n)` in a $W$-hyperbolic space
`(X, W)` with anchor `u`, initial point `x`, self-map `T`, and step sequence `α`. -/
def halpernSeq (W : WHyperbolicSpace X) (T : X → X) (α : ℕ → ℝ) (u x : X) : ℕ → X
  | 0 => x
  | n + 1 => W u (T (halpernSeq W T α u x n)) (α n)

/-- Definitional equation unfolding `halpernSeq`. -/
theorem halpernSeq_def (W : WHyperbolicSpace X) (T : X → X) (α : ℕ → ℝ) (u x : X) :
    ∀ n : ℕ, halpernSeq W T α u x n =
      match n with | 0 => x | m + 1 => W u (T (halpernSeq W T α u x m)) (α m)
  | 0 => rfl | _ + 1 => rfl

/-- Initial term of `halpernSeq`. -/
@[simp, grind =]
theorem halpernSeq_zero (W : WHyperbolicSpace X) (T : X → X) (α : ℕ → ℝ) (u x : X) :
    halpernSeq W T α u x 0 = x := by rfl

/-- Successor step of `halpernSeq`. -/
@[simp, grind =]
theorem halpernSeq_succ (W : WHyperbolicSpace X) (T : X → X) (α : ℕ → ℝ) (u x : X) (n : ℕ) :
    halpernSeq W T α u x (n + 1) = W u (T (halpernSeq W T α u x n)) (α n) := by rfl

/-- The sequential averaging method (SAM) `x 0 = x`, `x (n + 1) = W (f (x n)) (T (x n)) (α n)` in
a $W$-hyperbolic space `(X, W)` for self-maps `T, f`, step sequence `α`, and starting point `x`. -/
def samSeq (W : WHyperbolicSpace X) (T f : X → X) (α : ℕ → ℝ) (x : X) : ℕ → X
  | 0 => x
  | n + 1 => W (f (samSeq W T f α x n)) (T (samSeq W T f α x n)) (α n)

/-- Definitional equation unfolding `samSeq`. -/
theorem samSeq_def (W : WHyperbolicSpace X) (T f : X → X) (α : ℕ → ℝ) (x : X) :
    ∀ n : ℕ, samSeq W T f α x n =
      match n with | 0 => x | m + 1 => W (f (samSeq W T f α x m)) (T (samSeq W T f α x m)) (α m)
  | 0 => rfl | _ + 1 => rfl

/-- Initial term of `samSeq`. -/
@[simp, grind =]
theorem samSeq_zero (W : WHyperbolicSpace X) (T f : X → X) (α : ℕ → ℝ) (x : X) :
    samSeq W T f α x 0 = x := by rfl

/-- Successor step of `samSeq`. -/
@[simp, grind =]
theorem samSeq_succ (W : WHyperbolicSpace X) (T f : X → X) (α : ℕ → ℝ) (x : X) (n : ℕ) :
    samSeq W T f α x (n + 1) = W (f (samSeq W T f α x n)) (T (samSeq W T f α x n)) (α n) := by rfl

/-- Specializing `samSeq` to a constant contraction `f = fun _ ↦ u` recovers `halpernSeq`. -/
theorem samSeq_const_eq_halpernSeq (W : WHyperbolicSpace X) (T : X → X) (α : ℕ → ℝ) (u x : X) :
    samSeq W T (fun _ ↦ u) α x = halpernSeq W T α u x :=
  funext fun n ↦ by induction n with
    | zero => rfl
    | succ n ih => simp only [samSeq_succ, halpernSeq_succ, ih]

/-- The alternative iterative method (AIM) `x 0 = x`, `x (n + 1) = T (W (f (x n)) (x n) (α n))` in
a $W$-hyperbolic space `(X, W)` for self-maps `T, f`, step sequence `α`, and starting point `x`. -/
def altIterSeq (W : WHyperbolicSpace X) (T f : X → X) (α : ℕ → ℝ) (x : X) : ℕ → X
  | 0 => x
  | n + 1 => T (W (f (altIterSeq W T f α x n)) (altIterSeq W T f α x n) (α n))

/-- Definitional equation unfolding `altIterSeq`. -/
theorem altIterSeq_def (W : WHyperbolicSpace X) (T f : X → X) (α : ℕ → ℝ) (x : X) :
    ∀ n : ℕ, altIterSeq W T f α x n =
      match n with
      | 0 => x
      | m + 1 => T (W (f (altIterSeq W T f α x m)) (altIterSeq W T f α x m) (α m))
  | 0 => rfl | _ + 1 => rfl

/-- Initial term of `altIterSeq`. -/
@[simp, grind =]
theorem altIterSeq_zero (W : WHyperbolicSpace X) (T f : X → X) (α : ℕ → ℝ) (x : X) :
    altIterSeq W T f α x 0 = x := by rfl

/-- Successor step of `altIterSeq`. -/
@[simp, grind =]
theorem altIterSeq_succ (W : WHyperbolicSpace X) (T f : X → X) (α : ℕ → ℝ) (x : X) (n : ℕ) :
    altIterSeq W T f α x (n + 1) =
      T (W (f (altIterSeq W T f α x n)) (altIterSeq W T f α x n) (α n)) := by rfl

end Iterations

/-! ### 3. Shared SAM/AIM Parameter Bounds and Rate-Extraction Reduction -/

section SharedBounds

/-- For `ρ < 1`, setting `J = 2 * ⌈1 / (1 - ρ)⌉₊`, the step parameters
`1 - 2 / ((1 - ρ) * (n + J))` lie in `[0, 1]` for all `n : ℕ`. -/
theorem samSeq_param_mem_Icc {ρ : ℝ} (hρ₁ : ρ < 1) (n : ℕ) :
    1 - 2 / ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ))) ∈ Icc (0 : ℝ) 1 := by
  have hγ : 0 < 1 - ρ := sub_pos.2 hρ₁
  have h1 : 1 ≤ (1 - ρ) * (⌈1 / (1 - ρ)⌉₊ : ℝ) :=
    (show (1 : ℝ) = (1 - ρ) * (1 / (1 - ρ)) by field_simp [hγ.ne']).trans_le
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hγ.le)
  have hden_ge : 2 ≤ (1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)) := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; push_cast; nlinarith
  have hden_pos := lt_of_lt_of_le two_pos hden_ge
  exact ⟨sub_nonneg.2 ((div_le_one hden_pos).2 hden_ge),
    sub_le_self _ (div_nonneg zero_le_two hden_pos.le)⟩

/-- Shared Sabach--Shtern reduction yielding the $O(1 / (n + J))$ step-displacement bound for both
SAM and the alternative iterative method. -/
theorem samParam_sabach_shtern_div {X : Type*} [PseudoMetricSpace X]
    {seq : ℕ → X} {c : ℕ → ℝ} {ρ M : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hM0 : 0 ≤ M)
    (hs₀ : dist (seq 1) (seq 0) ≤ 2 * M) (hc : ∀ m, c m ≤ 2 * M)
    (hrec : ∀ m,
      let α : ℕ → ℝ := fun k ↦ 1 - 2 / ((1 - ρ) * ((k : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))
      dist (seq (m + 2)) (seq (m + 1)) ≤
        (1 - (1 - ρ) * (1 - α (m + 1))) * dist (seq (m + 1)) (seq m) + |α (m + 1) - α m| * c m)
    (n : ℕ) :
    dist (seq (n + 1)) (seq n) ≤ 2 * M * ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ) /
      ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ))) := by
  set a : ℕ → ℝ := fun k ↦ 2 / ((1 - ρ) * ((k : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))
  have hγ : 0 < 1 - ρ := sub_pos.2 hρ₁
  have hK : 1 ≤ ⌈1 / (1 - ρ)⌉₊ := Nat.ceil_pos.2 (one_div_pos.2 hγ)
  have hJ : (2 : ℝ) ≤ ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * _)
  have hss := sabachShtern_le (L := 2 * M) (J := ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ))
    (N := 2) (γ := 1 - ρ) (by linarith) le_rfl hJ hγ (by linarith) (a := a)
    (s := fun k ↦ dist (seq (k + 1)) (seq k)) (fun _ ↦ rfl) hc hs₀ (fun m ↦ by
      have hden0 : 0 < (1 - ρ) * ((m : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)) := by positivity
      have ha_sub : 0 ≤ a m - a (m + 1) := sub_nonneg.2
        (div_le_div_of_nonneg_left zero_le_two hden0 (by push_cast; gcongr; linarith))
      have hm : dist (seq (m + 2)) (seq (m + 1)) ≤
          (1 - (1 - ρ) * (1 - (1 - a (m + 1)))) * dist (seq (m + 1)) (seq m) +
            |(1 - a (m + 1)) - (1 - a m)| * c m := hrec m
      have h1 : 1 - (1 - a (m + 1)) = a (m + 1) := by ring
      have h2 : |(1 - a (m + 1)) - (1 - a m)| = a m - a (m + 1) := by
        rw [show (1 - a (m + 1)) - (1 - a m) = a m - a (m + 1) by ring, abs_of_nonneg ha_sub]
      simpa only [h1, h2] using hm) n
  rwa [show ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ) * (2 * M) =
    2 * M * ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ) by ring] at hss

/-- Shared residual bound extraction for both SAM and the alternative iterative method. -/
theorem samParam_apply_le_div {X : Type*} [PseudoMetricSpace X]
    {T : X → X} {seq : ℕ → X} {c ρ M : ℝ} (hρ₁ : ρ < 1) (n : ℕ)
    (hstep : dist (seq n) (T (seq n)) ≤ dist (seq (n + 1)) (seq n) +
      (1 - (1 - 2 / ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ))))) * c)
    (hsucc : dist (seq (n + 1)) (seq n) ≤ 2 * M * ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ) /
      ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ))))
    (hc : c ≤ 2 * M) :
    dist (T (seq n)) (seq n) ≤ 2 * M * (((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ) + 2) /
      ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ))) := by
  set a := 2 / ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))
  have h1α : 0 ≤ 1 - (1 - a) := sub_nonneg.2 (samSeq_param_mem_Icc hρ₁ n).2
  rw [dist_comm]
  calc dist (seq n) (T (seq n)) ≤ dist (seq (n + 1)) (seq n) + (1 - (1 - a)) * c := hstep
    _ ≤ 2 * M * ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ) /
          ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ))) + (1 - (1 - a)) * (2 * M) := by
        gcongr
    _ = 2 * M * (((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ) + 2) /
          ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ))) := by dsimp only [a]; ring

private lemma rate_of_sam_div {b : ℕ → ℝ} {ρ : ℝ} (hρ₁ : ρ < 1) {C : ℕ}
    (hC_ge : 2 * ⌈1 / (1 - ρ)⌉₊ ≤ C * ⌈1 / (1 - ρ)⌉₊)
    (hb : ∀ n : ℕ, b n ≤ (C : ℝ) / ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) :
    IsConvergenceRate b (fun k ↦ C * ⌈1 / (1 - ρ)⌉₊ * (k + 1) - 2 * ⌈1 / (1 - ρ)⌉₊) := by
  set K : ℕ := ⌈1 / (1 - ρ)⌉₊; have hγ : 0 < 1 - ρ := sub_pos.2 hρ₁
  have hK_pos : 1 ≤ K := Nat.ceil_pos.2 (one_div_pos.2 hγ)
  have hK_ge : 1 / (1 - ρ) ≤ (K : ℝ) := Nat.le_ceil _
  refine isConvergenceRate_nat_sub (N₀ := 0) (K := C * K) (D := 2 * K) (by omega) (by omega)
    fun n _ ↦ ?_
  have hden : 0 < (n : ℝ) + ((2 * K : ℕ) : ℝ) := by
    have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    push_cast; positivity
  calc b n ≤ (C : ℝ) / ((1 - ρ) * ((n : ℝ) + ((2 * K : ℕ) : ℝ))) := hb n
    _ = ((C : ℝ) * (1 / (1 - ρ))) / ((n : ℝ) + ((2 * K : ℕ) : ℝ)) := by
        field_simp [hγ.ne', hden.ne']
    _ ≤ ((C : ℝ) * (K : ℝ)) / ((n : ℝ) + ((2 * K : ℕ) : ℝ)) := by gcongr
    _ = ((C * K : ℕ) : ℝ) / ((n : ℝ) + ((2 * K : ℕ) : ℝ)) := by push_cast; ring

/-- Shared conversion from $O(1 / (n + J))$ bounds to the explicit linear rates of asymptotic
regularity and $T$-asymptotic regularity (`\eqref{def-rate-as-reg-SAM}`,
`\eqref{def-rate-T-as-reg-SAM}`) for both SAM and the alternative iterative method. -/
theorem rates_of_sam_hyperbolic_bounds {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {seq : ℕ → X} {ρ : ℝ} (hρ₁ : ρ < 1) {M : ℕ} (hM : 1 ≤ M)
    (hsucc : ∀ n : ℕ, dist (seq (n + 1)) (seq n) ≤ 2 * (M : ℝ) * ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ) /
      ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ))))
    (happ : ∀ n : ℕ, dist (T (seq n)) (seq n) ≤ 2 * (M : ℝ) * (((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ) + 2) /
      ((1 - ρ) * ((n : ℝ) + ((2 * ⌈1 / (1 - ρ)⌉₊ : ℕ) : ℝ)))) :
    IsConvergenceRate (fun n ↦ dist (seq n) (seq (n + 1)))
        (fun k ↦ 4 * M * ⌈1 / (1 - ρ)⌉₊ ^ 2 * (k + 1) - 2 * ⌈1 / (1 - ρ)⌉₊) ∧
      IsAsymptoticallyRegular seq ∧
      IsConvergenceRate (fun n ↦ dist (seq n) (T (seq n)))
        (fun k ↦ (4 * M * ⌈1 / (1 - ρ)⌉₊ ^ 2 + 4 * M * ⌈1 / (1 - ρ)⌉₊) * (k + 1) -
          2 * ⌈1 / (1 - ρ)⌉₊) ∧
      IsMapAsymptoticallyRegular T seq := by
  set K : ℕ := ⌈1 / (1 - ρ)⌉₊
  have hK_pos : 1 ≤ K := Nat.ceil_pos.2 (one_div_pos.2 (sub_pos.2 hρ₁))
  have h2le1 : 2 * K ≤ 4 * M * K * K := by
    have h1 : K ≤ M * K * K :=
      (Nat.le_mul_of_pos_left K hM).trans (Nat.le_mul_of_pos_right _ hK_pos)
    linarith [Nat.mul_le_mul_left 4 h1]
  have hr1 : IsConvergenceRate (fun n ↦ dist (seq n) (seq (n + 1)))
      (fun k ↦ 4 * M * K ^ 2 * (k + 1) - 2 * K) := by
    have h := rate_of_sam_div (b := fun n ↦ dist (seq n) (seq (n + 1))) hρ₁ h2le1 fun n ↦ by
      rw [dist_comm]; exact (hsucc n).trans_eq (by push_cast; ring)
    simpa only [show 4 * M * K * ⌈1 / (1 - ρ)⌉₊ = 4 * M * K ^ 2 by dsimp only [K]; ring] using h
  have hr2 : IsConvergenceRate (fun n ↦ dist (seq n) (T (seq n)))
      (fun k ↦ (4 * M * K ^ 2 + 4 * M * K) * (k + 1) - 2 * K) := by
    have h := rate_of_sam_div (b := fun n ↦ dist (seq n) (T (seq n))) (C := 4 * M * K + 4 * M)
      hρ₁ (h2le1.trans (Nat.mul_le_mul_right K (Nat.le_add_right _ _))) fun n ↦ by
        rw [dist_comm]; exact (happ n).trans_eq (by push_cast; ring)
    simpa only [show (4 * M * K + 4 * M) * ⌈1 / (1 - ρ)⌉₊ = 4 * M * K ^ 2 + 4 * M * K by
      dsimp only [K]; ring] using h
  exact ⟨hr1, hr1.isAsymptoticallyRegular, hr2, hr2.isMapAsymptoticallyRegular⟩

/-- The closed interval `[-1, 1] ⊆ ℝ` is convex with respect to the canonical affine
$W$-hyperbolic structure on `ℝ`. -/
theorem isConvex_Icc_neg_one_one :
    (ofNormedSpace ℝ).toConicalBicombing.IsConvex (Icc (-1 : ℝ) 1) := by
  intro a ha b hb t ht
  rw [(ofNormedSpace ℝ).toConicalBicombing_apply, ofNormedSpace_apply, smul_eq_mul, smul_eq_mul]
  exact ⟨by nlinarith [ha.1, hb.1, ht.1, ht.2], by nlinarith [ha.2, hb.2, ht.1, ht.2]⟩

end SharedBounds

end Papers.arxiv_2303_05406
