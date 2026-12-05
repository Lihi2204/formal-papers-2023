module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars

/-!
# Generalized Catalan Numbers and the Majorant Functional Equation

This module formalizes the generalized Catalan (Fuss–Catalan) sequence $\widetilde{C}_{\mu,r}$
together with its exponential upper bound $\widetilde{C}_{\mu,r} \le 2^{r\mu}$ via prefix
encodings of $r$-ary plane trees, and develops the fixed-point majorant functional equation
$$v(X) = X \alpha(X) v(X)^r + h(X)$$
over `PowerSeries ℝ`, proving its iterative representation $V(X) = \sum_{\mu \ge 0} V_\mu(X)$,
closed-form piece formula $V_\mu(X) = \widetilde{C}_{\mu,r} X^\mu \alpha(X)^\mu h(X)^{(r-1)\mu+1}$,
uniqueness of formal power-series solutions, normal convergence and complex analyticity on a disc
around $0 \in \mathbb{C}$, and geometric coefficient bounds $v_j \le C' K'^j$.

## Main declarations

* `fussCatalan`, `fussCatalan_zero`, `fussCatalan_succ`, `fussCatalan_pos`,
  `fussCatalan_le_two_pow`: generalized Catalan numbers $\widetilde{C}_{\mu,r}$ and the bound
  $\widetilde{C}_{\mu,r} \le 2^{r\mu}$.
* `coeff_pow_eq_sum_antidiagonalTuple`, `coeff_mul_pow_eq_sum_antidiagonalTuple`,
  `coeff_X_pow_mul_pow`, `coeff_X_pow_mul_pow_of_lt`, `coeff_X_pow_mul_pow_of_le`:
  tuple-antidiagonal coefficient formulas for $w^r$, $\beta w^r$, and $X^E \beta w^r$.
* `majorantIterPiece`, `majorantIterPiece_zero`, `majorantIterPiece_succ`, `majorantIterPiece_eq`,
  `coeff_majorantIterPiece_eq_zero_of_lt`, `majorantSolution`, `majorantSolution_def`,
  `coeff_majorantSolution`, `constantCoeff_majorantSolution`, `coeff_zero_majorantSolution`,
  `coeff_succ_majorantSolution`, `majorantSolution_eq`, `eq_majorantSolution_of_fixed_point`:
  formal iterative construction and uniqueness for $v(X) = X \alpha(X) v(X)^r + h(X)$.
* `coeff_majorantSolution_nonneg`, `summable_majorantIterPiece_and_tsum_eq`,
  `tsum_majorantIterPiece_le`, `exists_radius_summable_majorantSolution`,
  `exists_geometric_bound_majorantSolution`: nonnegativity, normal convergence, complex
  analyticity near $0$, and geometric bounds on `majorantSolution` under standard Lean axioms.

## Source correspondence

In `nonlinear_moment_PDE_V11.tex`:
* Section 6.1, Step 3 (`\label{vj}`, lines 1172–1294):
  `fussCatalan`, `fussCatalan_le_two_pow`, `majorantIterPiece`, `majorantIterPiece_eq`,
  `majorantSolution`, `majorantSolution_eq`, `eq_majorantSolution_of_fixed_point`,
  `exists_radius_summable_majorantSolution`, `exists_geometric_bound_majorantSolution`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2309_01702

/-! ### Generalized Catalan (Fuss–Catalan) Numbers -/

private theorem mem_antidiagonalTuple_le {r μ : ℕ} {m : Fin r → ℕ}
    (hm : m ∈ Finset.Nat.antidiagonalTuple r μ) (i : Fin r) : m i ≤ μ := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hm
  exact hm ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Generalized Catalan (Fuss–Catalan) numbers $\widetilde{C}_{\mu,r}$, defined recursively by
`fussCatalan r 0 = 1` and
`fussCatalan r (μ + 1) = ∑ m ∈ Finset.Nat.antidiagonalTuple r μ, ∏ i : Fin r, fussCatalan r (m i)`.
-/
def fussCatalan (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | μ + 1 => ∑ m ∈ (Finset.Nat.antidiagonalTuple r μ).attach, ∏ i : Fin r, fussCatalan r (m.1 i)
termination_by μ => μ
decreasing_by exact Nat.lt_succ_of_le (mem_antidiagonalTuple_le m.2 i)

/-- Base value $\widetilde{C}_{0,r} = 1$ of the generalized Catalan sequence. -/
@[simp]
theorem fussCatalan_zero (r : ℕ) : fussCatalan r 0 = 1 := by rw [fussCatalan]

/-- Convolution recurrence for the generalized Catalan numbers $\widetilde{C}_{\mu+1,r}$. -/
theorem fussCatalan_succ (r μ : ℕ) :
    fussCatalan r (μ + 1) =
      ∑ m ∈ Finset.Nat.antidiagonalTuple r μ, ∏ i : Fin r, fussCatalan r (m i) := by
  conv_lhs => rw [fussCatalan]
  exact Finset.sum_attach (Finset.Nat.antidiagonalTuple r μ)
    fun m ↦ ∏ i : Fin r, fussCatalan r (m i)

/-- Every generalized Catalan number $\widetilde{C}_{\mu,r}$ is strictly positive when $1 \le r$. -/
theorem fussCatalan_pos {r : ℕ} (hr : 1 ≤ r) (μ : ℕ) : 0 < fussCatalan r μ := by
  induction μ with
  | zero => simp
  | succ μ ih =>
    rw [fussCatalan_succ]
    let m₀ : Fin r → ℕ := fun i ↦ if i = ⟨0, hr⟩ then μ else 0
    have hm₀ : m₀ ∈ Finset.Nat.antidiagonalTuple r μ := by
      rw [Finset.Nat.mem_antidiagonalTuple]; simp [m₀]
    have hprod : 0 < ∏ i : Fin r, fussCatalan r (m₀ i) := by
      refine Finset.prod_pos fun i _ ↦ ?_
      dsimp only [m₀]; split_ifs
      · exact ih
      · simp
    exact lt_of_lt_of_le hprod
      (Finset.single_le_sum (f := fun m ↦ ∏ i : Fin r, fussCatalan r (m i))
        (fun _ _ ↦ Nat.zero_le _) hm₀)

private inductive FussTree (r : ℕ) : Type
  | leaf : FussTree r
  | node : (Fin r → FussTree r) → FussTree r

private def FussTree.size {r : ℕ} : FussTree r → ℕ
  | .leaf => 0
  | .node f => (∑ i : Fin r, (f i).size) + 1

private def treeOfSizeZeroEquiv (r : ℕ) : {T : FussTree r // T.size = 0} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.leaf, rfl⟩
  left_inv := by rintro ⟨T, hT⟩; cases T with | leaf => rfl | node f => simp [FussTree.size] at hT
  right_inv := fun () ↦ rfl

private def treeOfSizeSuccToSigma {r μ : ℕ} :
    {T : FussTree r // T.size = μ + 1} →
      Σ m : Finset.Nat.antidiagonalTuple r μ, ∀ i : Fin r, {T : FussTree r // T.size = m.1 i}
  | ⟨.leaf, hT⟩ => absurd hT (Nat.zero_ne_add_one μ)
  | ⟨.node f, hT⟩ =>
    ⟨⟨fun i ↦ (f i).size, Finset.Nat.mem_antidiagonalTuple.mpr (Nat.succ.inj hT)⟩,
      fun i ↦ ⟨f i, rfl⟩⟩

private def treeOfSizeSuccEquiv (r μ : ℕ) :
    {T : FussTree r // T.size = μ + 1} ≃
      Σ m : Finset.Nat.antidiagonalTuple r μ, ∀ i : Fin r, {T : FussTree r // T.size = m.1 i} where
  toFun := treeOfSizeSuccToSigma
  invFun x :=
    ⟨.node fun i ↦ (x.2 i).1, by
      have hsum := (Finset.sum_congr rfl fun i _ ↦ (x.2 i).2).trans
        (Finset.Nat.mem_antidiagonalTuple.mp x.1.2)
      simp [FussTree.size, hsum]⟩
  left_inv := by
    rintro ⟨T, hT⟩; cases T with | leaf => exact absurd hT (Nat.zero_ne_add_one μ) | node f => rfl
  right_inv := by
    rintro ⟨⟨m, hm⟩, g⟩; dsimp only [treeOfSizeSuccToSigma]
    have haux : ∀ (m' : Fin r → ℕ) (hm' : m' ∈ Finset.Nat.antidiagonalTuple r μ)
        (_ : m' = m) (hsz : ∀ i, (g i).1.size = m' i),
        (⟨⟨m', hm'⟩, fun i ↦ ⟨(g i).1, hsz i⟩⟩ :
          Σ m : Finset.Nat.antidiagonalTuple r μ,
            ∀ i : Fin r, {T : FussTree r // T.size = m.1 i}) = ⟨⟨m, hm⟩, g⟩ := by
      rintro m' hm' rfl hsz; rfl
    exact haux _ _ (funext fun i ↦ (g i).2) fun _ ↦ rfl

private theorem finite_and_card_treeOfSize (r μ : ℕ) :
    Finite {T : FussTree r // T.size = μ} ∧
      Nat.card {T : FussTree r // T.size = μ} = fussCatalan r μ := by
  induction μ using Nat.strong_induction_on with
  | ind μ ih =>
    cases μ with
    | zero =>
      refine ⟨Finite.of_equiv Unit (treeOfSizeZeroEquiv r).symm, ?_⟩
      rw [Nat.card_congr (treeOfSizeZeroEquiv r), Nat.card_unique, fussCatalan_zero]
    | succ μ =>
      have hFinChild : ∀ (m : Finset.Nat.antidiagonalTuple r μ) (i : Fin r),
          Finite {T : FussTree r // T.size = m.1 i} :=
        fun m i ↦ (ih (m.1 i) (Nat.lt_succ_of_le (mem_antidiagonalTuple_le m.2 i))).1
      have hFinPi : ∀ m : Finset.Nat.antidiagonalTuple r μ,
          Finite (∀ i : Fin r, {T : FussTree r // T.size = m.1 i}) := fun m ↦ by
        have := hFinChild m; exact Pi.finite
      have hFinSigma : Finite (Σ m : Finset.Nat.antidiagonalTuple r μ,
          ∀ i : Fin r, {T : FussTree r // T.size = m.1 i}) := Finite.instSigma
      refine ⟨Finite.of_equiv _ (treeOfSizeSuccEquiv r μ).symm, ?_⟩
      rw [Nat.card_congr (treeOfSizeSuccEquiv r μ), Nat.card_sigma]
      have hpi : ∀ m : Finset.Nat.antidiagonalTuple r μ,
          Nat.card (∀ i : Fin r, {T : FussTree r // T.size = m.1 i}) =
            ∏ i : Fin r, fussCatalan r (m.1 i) := fun m ↦ by
        rw [Nat.card_pi]
        exact Finset.prod_congr rfl fun i _ ↦
          (ih (m.1 i) (Nat.lt_succ_of_le (mem_antidiagonalTuple_le m.2 i))).2
      simp_rw [hpi]
      rw [Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple r μ)
        (fun m ↦ ∏ i : Fin r, fussCatalan r (m i)), ← fussCatalan_succ]

private def FussTree.encode {r : ℕ} : FussTree r → List Bool
  | .leaf => [false]
  | .node f => true :: (List.finRange r).flatMap fun i ↦ (f i).encode

private theorem FussTree.encode_append_inj {r : ℕ} :
    ∀ (T₁ T₂ : FussTree r) (l₁ l₂ : List Bool),
      T₁.encode ++ l₁ = T₂.encode ++ l₂ → T₁ = T₂ ∧ l₁ = l₂
  | .leaf, .leaf, l₁, l₂, h => by
    simp only [FussTree.encode, List.singleton_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | .leaf, .node _, _, _, h => by simp [FussTree.encode] at h
  | .node _, .leaf, _, _, h => by simp [FussTree.encode] at h
  | .node f, .node g, l₁, l₂, h => by
    simp only [FussTree.encode, List.cons_append, List.cons.injEq, true_and] at h
    have hflat : ∀ (xs : List (Fin r)) (l₁ l₂ : List Bool),
        (xs.flatMap fun i ↦ (f i).encode) ++ l₁ = (xs.flatMap fun i ↦ (g i).encode) ++ l₂ →
          (∀ i ∈ xs, f i = g i) ∧ l₁ = l₂ := by
      intro xs; induction xs with
      | nil => intro l₁ l₂ hnil; simpa using hnil
      | cons i xs ih =>
        intro l₁ l₂ hcons
        simp only [List.flatMap_cons, List.append_assoc] at hcons
        obtain ⟨hfg, hrest⟩ := FussTree.encode_append_inj (f i) (g i)
          ((xs.flatMap fun j ↦ (f j).encode) ++ l₁)
          ((xs.flatMap fun j ↦ (g j).encode) ++ l₂) hcons
        obtain ⟨hxs, hl⟩ := ih l₁ l₂ hrest
        refine ⟨fun j hj ↦ ?_, hl⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact hfg
        · exact hxs j hj'
    obtain ⟨hall, hl⟩ := hflat (List.finRange r) l₁ l₂ h
    exact ⟨congrArg FussTree.node (funext fun i ↦ hall i (List.mem_finRange i)), hl⟩

private theorem FussTree.length_encode {r : ℕ} :
    ∀ T : FussTree r, T.encode.length = r * T.size + 1
  | .leaf => by simp [FussTree.encode, FussTree.size]
  | .node f => by
    have ih : ∀ i : Fin r, (f i).encode.length = r * (f i).size + 1 :=
      fun i ↦ FussTree.length_encode (f i)
    simp only [FussTree.encode, FussTree.size, List.length_cons, List.length_flatMap]
    have hmap : ((List.finRange r).map fun i ↦ (f i).encode.length).sum =
        ∑ i : Fin r, (r * (f i).size + 1) := by
      rw [← Fin.sum_univ_def]; exact Finset.sum_congr rfl fun i _ ↦ ih i
    rw [hmap, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, mul_one]; ring

private theorem FussTree.exists_encode_eq_append_false {r : ℕ} (hr : 1 ≤ r) (T : FussTree r) :
    ∃ init : List Bool, T.encode = init ++ [false] := by
  induction T with
  | leaf => exact ⟨[], rfl⟩
  | node f ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    obtain ⟨initLast, hLast⟩ := ih (Fin.last k)
    refine ⟨true :: (((List.finRange k).map Fin.castSucc).flatMap (fun i ↦ (f i).encode) ++
      initLast), ?_⟩
    simp [FussTree.encode, List.finRange_succ_last, hLast, List.append_assoc]

private theorem FussTree.encode_eq_dropLast_append_false {r : ℕ} (hr : 1 ≤ r) (T : FussTree r) :
    T.encode = T.encode.dropLast ++ [false] := by
  obtain ⟨init, hinit⟩ := T.exists_encode_eq_append_false hr
  rw [hinit, List.dropLast_concat]

private def FussTree.toVector {r μ : ℕ} (hr : 1 ≤ r)
    (T : {T : FussTree r // T.size = μ}) : List.Vector Bool (r * μ) :=
  ⟨T.1.encode.dropLast, by
    have hlen := T.1.length_encode
    have hdrop := congrArg List.length (T.1.encode_eq_dropLast_append_false hr)
    simp only [List.length_append, List.length_singleton, T.2] at hdrop hlen; omega⟩

private theorem FussTree.toVector_injective {r μ : ℕ} (hr : 1 ≤ r) :
    Function.Injective (FussTree.toVector (μ := μ) hr) := by
  intro T₁ T₂ h
  have hdrop : T₁.1.encode.dropLast = T₂.1.encode.dropLast := congrArg Subtype.val h
  have henc : T₁.1.encode ++ [] = T₂.1.encode ++ [] := by
    rw [List.append_nil, List.append_nil, T₁.1.encode_eq_dropLast_append_false hr,
      T₂.1.encode_eq_dropLast_append_false hr, hdrop]
  exact Subtype.ext (FussTree.encode_append_inj T₁.1 T₂.1 [] [] henc).1

/-- Exponential bound $\widetilde{C}_{\mu,r} \le 2^{r\mu}$ on the generalized Catalan numbers for
$1 \le r$ and $\mu \ge 0$, proved via prefix encodings of $r$-ary plane trees. -/
theorem fussCatalan_le_two_pow {r : ℕ} (hr : 1 ≤ r) (μ : ℕ) :
    fussCatalan r μ ≤ 2 ^ (r * μ) := by
  rw [← (finite_and_card_treeOfSize r μ).2]
  let emb : {T : FussTree r // T.size = μ} → (Fin (r * μ) → Bool) :=
    fun T i ↦ (FussTree.toVector hr T).get i
  have hemb : Function.Injective emb := fun T₁ T₂ h ↦
    FussTree.toVector_injective hr (List.Vector.ext (congrFun h))
  refine (Nat.card_le_card_of_injective emb hemb).trans_eq ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_fin]

/-! ### Antidiagonal Tuple Power-Series Coefficient Identities -/

private theorem sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (r d : ℕ)
    (f : (Fin (r + 1) → ℕ) → M) :
    ∑ t ∈ Finset.Nat.antidiagonalTuple (r + 1) d, f t =
      ∑ p ∈ Finset.antidiagonal d,
        ∑ m ∈ Finset.Nat.antidiagonalTuple r p.2, f (Fin.cons p.1 m) := by
  refine Eq.trans ?_ (Finset.sum_sigma (Finset.antidiagonal d)
    (fun p ↦ Finset.Nat.antidiagonalTuple r p.2) fun x ↦ f (Fin.cons x.1.1 x.2))
  refine Finset.sum_bij (fun t _ ↦ ⟨(t 0, ∑ i : Fin r, t i.succ), Fin.tail t⟩)
    (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun t _ ↦ ?_)
  · rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at ht
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple]
    exact ⟨ht, rfl⟩
  · simp only [Sigma.mk.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨h0, _⟩, htail⟩
    rw [← Fin.cons_self_tail t₁, ← Fin.cons_self_tail t₂, h0, eq_of_heq htail]
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hx
    refine ⟨Fin.cons x.1.1 x.2, ?_, Sigma.ext (by ext <;> simp [hx.2]) (by simp)⟩
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]; simp [hx.2, hx.1]
  · dsimp only; rw [Fin.cons_self_tail]

private theorem coeff_prod_fin_eq_sum_antidiagonalTuple :
    ∀ (r k : ℕ) (f : Fin r → PowerSeries ℝ),
      PowerSeries.coeff k (∏ i : Fin r, f i) =
        ∑ m ∈ Finset.Nat.antidiagonalTuple r k, ∏ i : Fin r, PowerSeries.coeff (m i) (f i)
  | 0, 0, _ => by simp
  | 0, k + 1, _ => by simp
  | r + 1, k, f => by
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul, sum_antidiagonalTuple_succ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_prod_fin_eq_sum_antidiagonalTuple r p.2 (fun i ↦ f i.succ), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Fin.prod_univ_succ]; simp

/-- Coefficient of $w^r$ expressed over `Finset.Nat.antidiagonalTuple r k`. -/
theorem coeff_pow_eq_sum_antidiagonalTuple (r k : ℕ) (w : PowerSeries ℝ) :
    PowerSeries.coeff k (w ^ r) =
      ∑ m ∈ Finset.Nat.antidiagonalTuple r k, ∏ i : Fin r, PowerSeries.coeff (m i) w := by
  rw [show w ^ r = ∏ _i : Fin r, w by simp, coeff_prod_fin_eq_sum_antidiagonalTuple]

/-- Coefficient of $\beta w^r$ expressed over `Finset.Nat.antidiagonalTuple (r + 1) d`. -/
theorem coeff_mul_pow_eq_sum_antidiagonalTuple (r d : ℕ) (β w : PowerSeries ℝ) :
    PowerSeries.coeff d (β * w ^ r) =
      ∑ t ∈ Finset.Nat.antidiagonalTuple (r + 1) d,
        PowerSeries.coeff (t 0) β * ∏ i : Fin r, PowerSeries.coeff (t i.succ) w := by
  rw [PowerSeries.coeff_mul, sum_antidiagonalTuple_succ]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_pow_eq_sum_antidiagonalTuple, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by simp

/-- Explicit `Finset.Nat.antidiagonalTuple (r + 1)` formula for the $m$-th coefficient of
$X^E \beta w^r$. -/
theorem coeff_X_pow_mul_pow (r E m : ℕ) (β w : PowerSeries ℝ) :
    PowerSeries.coeff m (PowerSeries.X ^ E * β * w ^ r) =
      if E ≤ m then ∑ t ∈ Finset.Nat.antidiagonalTuple (r + 1) (m - E),
        PowerSeries.coeff (t 0) β * ∏ i : Fin r, PowerSeries.coeff (t i.succ) w
      else 0 := by
  rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
  split_ifs with hEm
  · exact coeff_mul_pow_eq_sum_antidiagonalTuple r (m - E) β w
  · rfl

/-- Vanishing of the $m$-th coefficient of $X^E \beta w^r$ for $m < E$. -/
theorem coeff_X_pow_mul_pow_of_lt {r E m : ℕ} (hm : m < E) (β w : PowerSeries ℝ) :
    PowerSeries.coeff m (PowerSeries.X ^ E * β * w ^ r) = 0 := by
  rw [coeff_X_pow_mul_pow, ite_eq_right (not_le.mpr hm)]

/-- Explicit `Finset.Nat.antidiagonalTuple (r + 1)` formula for the $m$-th coefficient of
$X^E \beta w^r$ when $E \le m$. -/
theorem coeff_X_pow_mul_pow_of_le {r E m : ℕ} (hm : E ≤ m) (β w : PowerSeries ℝ) :
    PowerSeries.coeff m (PowerSeries.X ^ E * β * w ^ r) =
      ∑ t ∈ Finset.Nat.antidiagonalTuple (r + 1) (m - E),
        PowerSeries.coeff (t 0) β * ∏ i : Fin r, PowerSeries.coeff (t i.succ) w := by
  rw [coeff_X_pow_mul_pow, ite_eq_left hm]

/-! ### Iterative Solution of the Majorant Functional Equation -/

/-- Recursive formal power-series pieces $V_\mu(X)$ for the majorant functional equation
$v(X) = X \alpha(X) v(X)^r + h(X)$, defined by $V_0(X) = h(X)$ and
$V_{\mu+1}(X) = X \alpha(X) \sum_{\mu_1 + \dots + \mu_r = \mu} V_{\mu_1}(X) \cdots V_{\mu_r}(X)$.
-/
noncomputable def majorantIterPiece (r : ℕ) (α h : PowerSeries ℝ) : ℕ → PowerSeries ℝ
  | 0 => h
  | μ + 1 => PowerSeries.X * α *
      ∑ m ∈ (Finset.Nat.antidiagonalTuple r μ).attach, ∏ i : Fin r, majorantIterPiece r α h (m.1 i)
termination_by μ => μ
decreasing_by exact Nat.lt_succ_of_le (mem_antidiagonalTuple_le m.2 i)

/-- Base piece $V_0(X) = h(X)$ of the majorant iteration. -/
@[simp]
theorem majorantIterPiece_zero (r : ℕ) (α h : PowerSeries ℝ) :
    majorantIterPiece r α h 0 = h := by rw [majorantIterPiece]

/-- Recursive step for $V_{\mu+1}(X)$ over `Finset.Nat.antidiagonalTuple r μ`. -/
theorem majorantIterPiece_succ (r : ℕ) (α h : PowerSeries ℝ) (μ : ℕ) :
    majorantIterPiece r α h (μ + 1) = PowerSeries.X * α *
      ∑ m ∈ Finset.Nat.antidiagonalTuple r μ, ∏ i : Fin r, majorantIterPiece r α h (m i) := by
  conv_lhs => rw [majorantIterPiece]
  congr 1
  exact Finset.sum_attach (Finset.Nat.antidiagonalTuple r μ)
    fun m ↦ ∏ i : Fin r, majorantIterPiece r α h (m i)

/-- Closed-form representation
$V_\mu(X) = \widetilde{C}_{\mu,r} X^\mu \alpha(X)^\mu h(X)^{(r-1)\mu + 1}$ for $1 \le r$ and all
$\mu \ge 0$. -/
theorem majorantIterPiece_eq {r : ℕ} (hr : 1 ≤ r) (α h : PowerSeries ℝ) (μ : ℕ) :
    majorantIterPiece r α h μ =
      (fussCatalan r μ : ℝ) • (PowerSeries.X ^ μ * α ^ μ * h ^ ((r - 1) * μ + 1)) := by
  induction μ using Nat.strong_induction_on with
  | ind μ ih =>
    cases μ with
    | zero => simp
    | succ μ =>
      rw [majorantIterPiece_succ]
      have hterm : ∀ m ∈ Finset.Nat.antidiagonalTuple r μ,
          (∏ i : Fin r, majorantIterPiece r α h (m i)) =
            ((∏ i : Fin r, fussCatalan r (m i) : ℕ) : ℝ) •
              (PowerSeries.X ^ μ * α ^ μ * h ^ ((r - 1) * (μ + 1) + 1)) := by
        intro m hm
        have hm_sum : ∑ i : Fin r, m i = μ := Finset.Nat.mem_antidiagonalTuple.mp hm
        have hrew : (∏ i : Fin r, majorantIterPiece r α h (m i)) =
            ∏ i : Fin r, PowerSeries.C (fussCatalan r (m i) : ℝ) *
              (PowerSeries.X ^ m i * α ^ m i * h ^ ((r - 1) * m i + 1)) :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [ih (m i) (Nat.lt_succ_of_le (mem_antidiagonalTuple_le hm i)),
              PowerSeries.smul_eq_C_mul]
        rw [hrew, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
          hm_sum, ← map_prod, Nat.cast_prod]
        have hexp : ∑ i : Fin r, ((r - 1) * m i + 1) = (r - 1) * (μ + 1) + 1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm_sum, Finset.sum_const, Finset.card_fin,
            smul_eq_mul, mul_one]
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; simp only [Nat.add_sub_cancel]; ring
        rw [hexp, PowerSeries.smul_eq_C_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Nat.cast_sum, ← fussCatalan_succ,
        PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]; ring

private theorem X_pow_dvd_majorantIterPiece (r : ℕ) (α h : PowerSeries ℝ) (μ : ℕ) :
    (PowerSeries.X : PowerSeries ℝ) ^ μ ∣ majorantIterPiece r α h μ := by
  induction μ using Nat.strong_induction_on with
  | ind μ ih =>
    cases μ with
    | zero => simp
    | succ μ =>
      rw [majorantIterPiece_succ]
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · cases μ <;> simp [pow_one]
      · obtain ⟨q, hq⟩ : (PowerSeries.X : PowerSeries ℝ) ^ μ ∣
            ∑ m ∈ Finset.Nat.antidiagonalTuple r μ,
              ∏ i : Fin r, majorantIterPiece r α h (m i) := by
          refine Finset.dvd_sum fun m hm ↦ ?_
          rw [← Finset.Nat.mem_antidiagonalTuple.mp hm, ← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
            ih (m i) (Nat.lt_succ_of_le (mem_antidiagonalTuple_le hm i))
        exact ⟨α * q, by rw [hq]; ring⟩

/-- Every iterative piece $V_\mu(X)$ has formal order at least $X^\mu$: its $j$-th coefficient
vanishes whenever $j < \mu$. -/
theorem coeff_majorantIterPiece_eq_zero_of_lt {r : ℕ} (α h : PowerSeries ℝ) {j μ : ℕ}
    (hj : j < μ) : PowerSeries.coeff j (majorantIterPiece r α h μ) = 0 :=
  (PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_majorantIterPiece r α h μ)) j hj

/-- Formal power-series sum $V(X) = \sum_{\mu \ge 0} V_\mu(X)$ solving the majorant functional
equation $v(X) = X \alpha(X) v(X)^r + h(X)$. -/
noncomputable def majorantSolution (r : ℕ) (α h : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun j ↦
    ∑ μ ∈ Finset.range (j + 1), PowerSeries.coeff j (majorantIterPiece r α h μ)

/-- Unfolding identity for `majorantSolution`. -/
theorem majorantSolution_def (r : ℕ) (α h : PowerSeries ℝ) :
    majorantSolution r α h = PowerSeries.mk fun j ↦
      ∑ μ ∈ Finset.range (j + 1), PowerSeries.coeff j (majorantIterPiece r α h μ) := by
  rw [majorantSolution]

/-- Coefficient formula `[X^j] V(X) = ∑_{μ = 0}^j [X^j] V_μ(X)` for `majorantSolution`. -/
theorem coeff_majorantSolution (r : ℕ) (α h : PowerSeries ℝ) (j : ℕ) :
    PowerSeries.coeff j (majorantSolution r α h) =
      ∑ μ ∈ Finset.range (j + 1), PowerSeries.coeff j (majorantIterPiece r α h μ) := by
  simp [majorantSolution]

/-- Constant coefficient of `majorantSolution r α h`, equal to the constant coefficient of $h$. -/
@[simp]
theorem constantCoeff_majorantSolution (r : ℕ) (α h : PowerSeries ℝ) :
    PowerSeries.constantCoeff (majorantSolution r α h) = PowerSeries.constantCoeff h := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_majorantSolution]; simp

/-- Zero-degree coefficient identity $v_0 = h_0$ for `majorantSolution`. -/
theorem coeff_zero_majorantSolution (r : ℕ) (α h : PowerSeries ℝ) :
    PowerSeries.coeff 0 (majorantSolution r α h) = PowerSeries.coeff 0 h := by simp

/-- Recursive formula $v_{j+1} = h_{j+1} + [X^j](\alpha(X) v(X)^r)$ for the coefficients of
`majorantSolution`. -/
theorem coeff_succ_majorantSolution (r : ℕ) (α h : PowerSeries ℝ) (j : ℕ) :
    PowerSeries.coeff (j + 1) (majorantSolution r α h) =
      PowerSeries.coeff (j + 1) h + PowerSeries.coeff j (α * (majorantSolution r α h) ^ r) := by
  rw [coeff_majorantSolution, Finset.sum_range_succ', majorantIterPiece_zero, add_comm]; congr 1
  have hstep : ∀ μ ∈ Finset.range (j + 1),
      PowerSeries.coeff (j + 1) (majorantIterPiece r α h (μ + 1)) =
        PowerSeries.coeff j (α * ∑ m ∈ Finset.Nat.antidiagonalTuple r μ,
          ∏ i : Fin r, majorantIterPiece r α h (m i)) := fun μ _ ↦ by
    rw [majorantIterPiece_succ, mul_assoc, PowerSeries.coeff_succ_X_mul]
  rw [Finset.sum_congr rfl hstep, ← map_sum, ← Finset.mul_sum, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  congr 1; have hp2_le : p.2 ≤ j := by have := Finset.mem_antidiagonal.mp hp; omega
  rw [map_sum, coeff_pow_eq_sum_antidiagonalTuple]
  have hinner : ∀ μ ∈ Finset.range (j + 1),
      PowerSeries.coeff p.2
        (∑ m ∈ Finset.Nat.antidiagonalTuple r μ, ∏ i : Fin r, majorantIterPiece r α h (m i)) =
        ∑ k ∈ Finset.Nat.antidiagonalTuple r p.2, ∑ m ∈ Finset.Nat.antidiagonalTuple r μ,
          ∏ i : Fin r, PowerSeries.coeff (k i) (majorantIterPiece r α h (m i)) := fun μ _ ↦ by
    rw [map_sum]; simp_rw [coeff_prod_fin_eq_sum_antidiagonalTuple]; exact Finset.sum_comm
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_sum : ∑ i : Fin r, k i = p.2 := Finset.Nat.mem_antidiagonalTuple.mp hk
  let SA := (Finset.range (j + 1)).biUnion fun μ ↦ Finset.Nat.antidiagonalTuple r μ
  have hdisj : (↑(Finset.range (j + 1)) : Set ℕ).PairwiseDisjoint
      (fun μ ↦ Finset.Nat.antidiagonalTuple r μ) := by
    intro μ₁ _ μ₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro m hm₁ hm₂
    exact hne ((Finset.Nat.mem_antidiagonalTuple.mp hm₁).symm.trans
      (Finset.Nat.mem_antidiagonalTuple.mp hm₂))
  rw [← Finset.sum_biUnion hdisj]
  let SB := Fintype.piFinset fun i : Fin r ↦ Finset.range (k i + 1)
  have hprod_expand : (∏ i : Fin r, PowerSeries.coeff (k i) (majorantSolution r α h)) =
      ∑ m ∈ SB, ∏ i : Fin r, PowerSeries.coeff (k i) (majorantIterPiece r α h (m i)) := by
    simp_rw [coeff_majorantSolution]
    exact Finset.prod_univ_sum (fun i : Fin r ↦ Finset.range (k i + 1))
      fun i μ ↦ PowerSeries.coeff (k i) (majorantIterPiece r α h μ)
  rw [hprod_expand]; refine (Finset.sum_subset (s₁ := SB) (s₂ := SA) ?_ ?_).symm
  · intro m hm; rw [Fintype.mem_piFinset] at hm
    have hm_le : ∑ i : Fin r, m i ≤ j :=
      (Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp (hm i))).trans
        (hk_sum.le.trans hp2_le)
    exact Finset.mem_biUnion.mpr ⟨∑ i : Fin r, m i, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le),
      Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩
  · intro m _ hmSB; rw [Fintype.mem_piFinset, not_forall] at hmSB
    obtain ⟨i, hi⟩ := hmSB; rw [Finset.mem_range, not_lt] at hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (coeff_majorantIterPiece_eq_zero_of_lt α h hi)

/-- The formal series `majorantSolution r α h` satisfies the functional equation
$v(X) = X \alpha(X) v(X)^r + h(X)$. -/
theorem majorantSolution_eq (r : ℕ) (α h : PowerSeries ℝ) :
    majorantSolution r α h = PowerSeries.X * α * (majorantSolution r α h) ^ r + h := by
  ext (_ | j)
  · simp
  · rw [coeff_succ_majorantSolution, map_add, mul_assoc, PowerSeries.coeff_succ_X_mul, add_comm]

/-- Uniqueness of formal power-series solutions to the fixed-point equation
$w = X \alpha w^r + h$: any solution $w$ equals `majorantSolution r α h`. -/
theorem eq_majorantSolution_of_fixed_point {r : ℕ} {α h w : PowerSeries ℝ}
    (hw : w = PowerSeries.X * α * w ^ r + h) : w = majorantSolution r α h := by
  let v := majorantSolution r α h
  have hv : v = PowerSeries.X * α * v ^ r + h := majorantSolution_eq r α h
  have hdvd : ∀ n : ℕ, (PowerSeries.X : PowerSeries ℝ) ^ n ∣ w - v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨q, hq⟩ := dvd_trans ih (sub_dvd_pow_sub_pow w v r)
      have hdiff : w - v = PowerSeries.X * α * (w ^ r - v ^ r) := by
        conv_lhs => rw [hw, hv]
        ring
      exact ⟨α * q, by rw [hdiff, hq]; ring⟩
  ext j
  have hj0 := (PowerSeries.X_pow_dvd_iff.mp (hdvd (j + 1))) j (Nat.lt_succ_self j)
  rwa [map_sub, sub_eq_zero] at hj0

/-! ### Normal Convergence, Analyticity, and Geometric Coefficient Bound -/

private theorem coeff_majorantIterPiece_nonneg {r : ℕ} {α h : PowerSeries ℝ}
    (hα : ∀ k, 0 ≤ PowerSeries.coeff k α) (hh : ∀ k, 0 ≤ PowerSeries.coeff k h) :
    ∀ μ j : ℕ, 0 ≤ PowerSeries.coeff j (majorantIterPiece r α h μ) := by
  intro μ
  induction μ using Nat.strong_induction_on with
  | ind μ ih =>
    cases μ with
    | zero => simpa using hh
    | succ μ =>
      rintro (_ | j)
      · exact (coeff_majorantIterPiece_eq_zero_of_lt (r := r) α h (Nat.zero_lt_succ μ)).ge
      · rw [majorantIterPiece_succ, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
        refine Finset.sum_nonneg fun p _ ↦ mul_nonneg (hα p.1) ?_
        rw [map_sum]; refine Finset.sum_nonneg fun m hm ↦ ?_
        rw [coeff_prod_fin_eq_sum_antidiagonalTuple]
        exact Finset.sum_nonneg fun k _ ↦ Finset.prod_nonneg fun i _ ↦
          ih (m i) (Nat.lt_succ_of_le (mem_antidiagonalTuple_le hm i)) (k i)

/-- If $\alpha$ and $h$ have nonnegative coefficients, then every coefficient of
`majorantSolution r α h` is nonnegative. -/
theorem coeff_majorantSolution_nonneg (r : ℕ) {α h : PowerSeries ℝ}
    (hα : ∀ k, 0 ≤ PowerSeries.coeff k α) (hh : ∀ k, 0 ≤ PowerSeries.coeff k h) (j : ℕ) :
    0 ≤ PowerSeries.coeff j (majorantSolution r α h) := by
  rw [coeff_majorantSolution]
  exact Finset.sum_nonneg fun μ _ ↦ coeff_majorantIterPiece_nonneg hα hh μ j

private theorem coeff_mul_nonneg {φ ψ : PowerSeries ℝ}
    (hφ : ∀ k, 0 ≤ PowerSeries.coeff k φ) (hψ : ∀ k, 0 ≤ PowerSeries.coeff k ψ) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (φ * ψ) := by
  rw [PowerSeries.coeff_mul]; exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hφ p.1) (hψ p.2)

private theorem coeff_pow_nonneg {φ : PowerSeries ℝ} (hφ : ∀ k, 0 ≤ PowerSeries.coeff k φ) :
    ∀ m n : ℕ, 0 ≤ PowerSeries.coeff n (φ ^ m)
  | 0, n => by rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | m + 1, n => by rw [pow_succ]; exact coeff_mul_nonneg (coeff_pow_nonneg hφ m) hφ n

private theorem summable_and_tsum_mul_of_nonneg {φ ψ : PowerSeries ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hφ : ∀ k, 0 ≤ PowerSeries.coeff k φ) (hψ : ∀ k, 0 ≤ PowerSeries.coeff k ψ)
    (hφ_sum : Summable fun k : ℕ ↦ PowerSeries.coeff k φ * x ^ k)
    (hψ_sum : Summable fun k : ℕ ↦ PowerSeries.coeff k ψ * x ^ k) :
    Summable (fun k : ℕ ↦ PowerSeries.coeff k (φ * ψ) * x ^ k) ∧
      (∑' k : ℕ, PowerSeries.coeff k (φ * ψ) * x ^ k) =
        (∑' k : ℕ, PowerSeries.coeff k φ * x ^ k) *
          (∑' k : ℕ, PowerSeries.coeff k ψ * x ^ k) := by
  let f : ℕ → ℝ := fun k ↦ PowerSeries.coeff k φ * x ^ k
  let g : ℕ → ℝ := fun k ↦ PowerSeries.coeff k ψ * x ^ k
  have hprod : Summable fun p : ℕ × ℕ ↦ f p.1 * g p.2 :=
    Summable.mul_of_nonneg hφ_sum hψ_sum (fun k ↦ mul_nonneg (hφ k) (pow_nonneg hx k))
      (fun k ↦ mul_nonneg (hψ k) (pow_nonneg hx k))
  have hrew : (fun n : ℕ ↦ PowerSeries.coeff n (φ * ψ) * x ^ n) =
      fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2 := by
    ext n; rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    dsimp only [f, g]; rw [← Finset.mem_antidiagonal.mp hp, pow_add]; ring
  rw [hrew]
  exact ⟨summable_sum_mul_antidiagonal_of_summable_mul hprod,
    (hφ_sum.tsum_mul_tsum_eq_tsum_sum_antidiagonal hψ_sum hprod).symm⟩

private theorem summable_and_tsum_pow_of_nonneg {φ : PowerSeries ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hφ : ∀ k, 0 ≤ PowerSeries.coeff k φ)
    (hφ_sum : Summable fun k : ℕ ↦ PowerSeries.coeff k φ * x ^ k) :
    ∀ m : ℕ,
      Summable (fun k : ℕ ↦ PowerSeries.coeff k (φ ^ m) * x ^ k) ∧
        (∑' k : ℕ, PowerSeries.coeff k (φ ^ m) * x ^ k) =
          (∑' k : ℕ, PowerSeries.coeff k φ * x ^ k) ^ m
  | 0 => by
    have heq : (fun k : ℕ ↦ PowerSeries.coeff k (1 : PowerSeries ℝ) * x ^ k) =
        fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k; rw [PowerSeries.coeff_one]; split_ifs with hk <;> simp [hk]
    simp only [pow_zero, heq]
    exact ⟨(hasSum_ite_eq 0 (1 : ℝ)).summable, (hasSum_ite_eq 0 (1 : ℝ)).tsum_eq⟩
  | m + 1 => by
    obtain ⟨hsum_m, htsum_m⟩ := summable_and_tsum_pow_of_nonneg hx hφ hφ_sum m
    obtain ⟨hsum_succ, htsum_succ⟩ :=
      summable_and_tsum_mul_of_nonneg hx (coeff_pow_nonneg hφ m) hφ hsum_m hφ_sum
    rw [pow_succ, pow_succ, ← htsum_m]
    exact ⟨hsum_succ, htsum_succ⟩

/-- Exact real power-series evaluation of the iterative piece $V_\mu(x)$ for $1 \le r$ and
$x \ge 0$ inside the common convergence region of $\alpha$ and $h$. -/
theorem summable_majorantIterPiece_and_tsum_eq {r : ℕ} (hr : 1 ≤ r) {α h : PowerSeries ℝ}
    {x : ℝ} (hx : 0 ≤ x) (hα : ∀ k, 0 ≤ PowerSeries.coeff k α)
    (hh : ∀ k, 0 ≤ PowerSeries.coeff k h)
    (hα_sum : Summable fun k : ℕ ↦ PowerSeries.coeff k α * x ^ k)
    (hh_sum : Summable fun k : ℕ ↦ PowerSeries.coeff k h * x ^ k) (μ : ℕ) :
    Summable (fun j : ℕ ↦ PowerSeries.coeff j (majorantIterPiece r α h μ) * x ^ j) ∧
      (∑' j : ℕ, PowerSeries.coeff j (majorantIterPiece r α h μ) * x ^ j) =
        (fussCatalan r μ : ℝ) * x ^ μ * (∑' k : ℕ, PowerSeries.coeff k α * x ^ k) ^ μ *
          (∑' k : ℕ, PowerSeries.coeff k h * x ^ k) ^ ((r - 1) * μ + 1) := by
  have hX_nonneg : ∀ k : ℕ, 0 ≤ PowerSeries.coeff k (PowerSeries.X : PowerSeries ℝ) := fun k ↦ by
    rw [PowerSeries.coeff_X]; split_ifs <;> norm_num
  have hX_eq : (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.X : PowerSeries ℝ) * x ^ k) =
      fun k : ℕ ↦ if k = 1 then x else 0 := by
    ext k; rw [PowerSeries.coeff_X]; split_ifs with hk <;> simp [hk]
  have hX_sum := hX_eq ▸ (hasSum_ite_eq 1 x).summable
  have hX_tsum : (∑' k, PowerSeries.coeff k (PowerSeries.X : PowerSeries ℝ) * x ^ k) = x :=
    hX_eq ▸ (hasSum_ite_eq 1 x).tsum_eq
  obtain ⟨hXpow_sum, hXpow_tsum⟩ := summable_and_tsum_pow_of_nonneg hx hX_nonneg hX_sum μ
  obtain ⟨hαpow_sum, hαpow_tsum⟩ := summable_and_tsum_pow_of_nonneg hx hα hα_sum μ
  obtain ⟨hhpow_sum, hhpow_tsum⟩ :=
    summable_and_tsum_pow_of_nonneg hx hh hh_sum ((r - 1) * μ + 1)
  obtain ⟨hXα_sum, hXα_tsum⟩ := summable_and_tsum_mul_of_nonneg hx
    (coeff_pow_nonneg hX_nonneg μ) (coeff_pow_nonneg hα μ) hXpow_sum hαpow_sum
  obtain ⟨hprod_sum, hprod_tsum⟩ := summable_and_tsum_mul_of_nonneg hx
    (coeff_mul_nonneg (coeff_pow_nonneg hX_nonneg μ) (coeff_pow_nonneg hα μ))
    (coeff_pow_nonneg hh ((r - 1) * μ + 1)) hXα_sum hhpow_sum
  have hpiece : (fun j : ℕ ↦ PowerSeries.coeff j (majorantIterPiece r α h μ) * x ^ j) =
      fun j : ℕ ↦ (fussCatalan r μ : ℝ) *
        (PowerSeries.coeff j (PowerSeries.X ^ μ * α ^ μ * h ^ ((r - 1) * μ + 1)) * x ^ j) := by
    ext j; rw [majorantIterPiece_eq hr α h μ, PowerSeries.coeff_smul, smul_eq_mul, mul_assoc]
  rw [hpiece]; refine ⟨hprod_sum.mul_left (fussCatalan r μ : ℝ), ?_⟩
  rw [hprod_sum.tsum_mul_left, hprod_tsum, hXα_tsum, hXpow_tsum, hX_tsum, hαpow_tsum, hhpow_tsum]
  ring

/-- Upper bound $V_\mu(x) \le h(x) (2^r \alpha(x) h(x)^{r-1} x)^\mu$ on the real evaluation of the
$\mu$-th iterative piece for $1 \le r$ and $x \ge 0$. -/
theorem tsum_majorantIterPiece_le {r : ℕ} (hr : 1 ≤ r) {α h : PowerSeries ℝ}
    {x : ℝ} (hx : 0 ≤ x) (hα : ∀ k, 0 ≤ PowerSeries.coeff k α)
    (hh : ∀ k, 0 ≤ PowerSeries.coeff k h)
    (hα_sum : Summable fun k : ℕ ↦ PowerSeries.coeff k α * x ^ k)
    (hh_sum : Summable fun k : ℕ ↦ PowerSeries.coeff k h * x ^ k) (μ : ℕ) :
    (∑' j : ℕ, PowerSeries.coeff j (majorantIterPiece r α h μ) * x ^ j) ≤
      (∑' k : ℕ, PowerSeries.coeff k h * x ^ k) *
        ((2 : ℝ) ^ r * (∑' k : ℕ, PowerSeries.coeff k α * x ^ k) *
          (∑' k : ℕ, PowerSeries.coeff k h * x ^ k) ^ (r - 1) * x) ^ μ := by
  rw [(summable_majorantIterPiece_and_tsum_eq hr hx hα hh hα_sum hh_sum μ).2]
  have hA0 : 0 ≤ ∑' k : ℕ, PowerSeries.coeff k α * x ^ k :=
    tsum_nonneg fun k ↦ mul_nonneg (hα k) (pow_nonneg hx k)
  have hH0 : 0 ≤ ∑' k : ℕ, PowerSeries.coeff k h * x ^ k :=
    tsum_nonneg fun k ↦ mul_nonneg (hh k) (pow_nonneg hx k)
  have hCat : (fussCatalan r μ : ℝ) ≤ ((2 : ℝ) ^ r) ^ μ := by
    rw [← pow_mul]; exact_mod_cast fussCatalan_le_two_pow hr μ
  have hrest0 := mul_nonneg (mul_nonneg (pow_nonneg hx μ) (pow_nonneg hA0 μ))
    (pow_nonneg hH0 ((r - 1) * μ + 1))
  have hstep := mul_le_mul_of_nonneg_right hCat hrest0
  have hrew : ((2 : ℝ) ^ r) ^ μ * (x ^ μ * (∑' k : ℕ, PowerSeries.coeff k α * x ^ k) ^ μ *
      (∑' k : ℕ, PowerSeries.coeff k h * x ^ k) ^ ((r - 1) * μ + 1)) =
      (∑' k : ℕ, PowerSeries.coeff k h * x ^ k) *
        ((2 : ℝ) ^ r * (∑' k : ℕ, PowerSeries.coeff k α * x ^ k) *
          (∑' k : ℕ, PowerSeries.coeff k h * x ^ k) ^ (r - 1) * x) ^ μ := by
    rw [pow_add, pow_one, pow_mul]; ring
  linarith

private theorem summable_and_tsum_le_of_geom_bound {φ : PowerSeries ℝ}
    (hφ_nonneg : ∀ k, 0 ≤ PowerSeries.coeff k φ) {C B x : ℝ}
    (hC : 0 < C) (hB : 0 < B) (hx0 : 0 ≤ x) (hBx : B * x ≤ 1 / 2)
    (hφ : ∀ k, PowerSeries.coeff k φ ≤ C * B ^ k) :
    Summable (fun k : ℕ ↦ PowerSeries.coeff k φ * x ^ k) ∧
      (∑' k : ℕ, PowerSeries.coeff k φ * x ^ k) ≤ 2 * C := by
  have hmaj_sum : Summable fun k : ℕ ↦ C * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hterm : ∀ k : ℕ, PowerSeries.coeff k φ * x ^ k ≤ C * (1 / 2 : ℝ) ^ k := fun k ↦ by
    calc
      PowerSeries.coeff k φ * x ^ k ≤ (C * B ^ k) * x ^ k :=
        mul_le_mul_of_nonneg_right (hφ k) (pow_nonneg hx0 k)
      _ = C * (B * x) ^ k := by rw [mul_assoc, ← mul_pow]
      _ ≤ C * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hB.le hx0) hBx k) hC.le
  have hsum :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hφ_nonneg k) (pow_nonneg hx0 k)) hterm hmaj_sum
  refine ⟨hsum, (hsum.tsum_le_tsum hterm hmaj_sum).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; linarith

private theorem exists_radius_coeff_mul_pow_le_majorantSolution {r : ℕ} (hr : 1 ≤ r)
    {α h : PowerSeries ℝ}
    (hα_nonneg : ∀ k, 0 ≤ PowerSeries.coeff k α) (hh_nonneg : ∀ k, 0 ≤ PowerSeries.coeff k h)
    (hα_bound : ∃ Cα > 0, ∃ Bα > 0, ∀ k, PowerSeries.coeff k α ≤ Cα * Bα ^ k)
    (hh_bound : ∃ Ch > 0, ∃ Bh > 0, ∀ k, PowerSeries.coeff k h ≤ Ch * Bh ^ k) :
    ∃ ρ' > 0, ∃ M > 0, ∀ j : ℕ, PowerSeries.coeff j (majorantSolution r α h) * ρ' ^ j ≤ M := by
  rcases hα_bound with ⟨Cα, hCα, Bα, hBα, hα_le⟩
  rcases hh_bound with ⟨Ch, hCh, Bh, hBh, hh_le⟩
  let Bmax : ℝ := max Bα Bh
  have hBmax_pos : 0 < Bmax := lt_max_of_lt_left hBα
  let ρ : ℝ := (2 * Bmax)⁻¹
  have hρ_pos : 0 < ρ := inv_pos.mpr (by linarith)
  let L : ℝ := (2 : ℝ) ^ r * (2 * Cα) * (2 * Ch) ^ (r - 1) + 1
  have hL_pos : 0 < L := by
    have h0 : 0 ≤ (2 : ℝ) ^ r * (2 * Cα) * (2 * Ch) ^ (r - 1) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (pow_nonneg (by linarith) _)
    linarith
  let ρ' : ℝ := min ρ (2 * L)⁻¹
  have hρ'_pos : 0 < ρ' := lt_min hρ_pos (inv_pos.mpr (by linarith))
  have hρ'_le_L : L * ρ' ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le).trans_eq (by field_simp [hL_pos.ne'])
  have hBα_ρ' : Bα * ρ' ≤ 1 / 2 :=
    (mul_le_mul (le_max_left Bα Bh) (min_le_left _ _) hρ'_pos.le hBmax_pos.le).trans_eq
      (by dsimp only [ρ, Bmax]; field_simp [hBmax_pos.ne'])
  have hBh_ρ' : Bh * ρ' ≤ 1 / 2 :=
    (mul_le_mul (le_max_right Bα Bh) (min_le_left _ _) hρ'_pos.le hBmax_pos.le).trans_eq
      (by dsimp only [ρ, Bmax]; field_simp [hBmax_pos.ne'])
  obtain ⟨hα_sum, hα_tsum⟩ :=
    summable_and_tsum_le_of_geom_bound hα_nonneg hCα hBα hρ'_pos.le hBα_ρ' hα_le
  obtain ⟨hh_sum, hh_tsum⟩ :=
    summable_and_tsum_le_of_geom_bound hh_nonneg hCh hBh hρ'_pos.le hBh_ρ' hh_le
  have hA0 : 0 ≤ ∑' k : ℕ, PowerSeries.coeff k α * ρ' ^ k :=
    tsum_nonneg fun k ↦ mul_nonneg (hα_nonneg k) (pow_nonneg hρ'_pos.le k)
  have hH0 : 0 ≤ ∑' k : ℕ, PowerSeries.coeff k h * ρ' ^ k :=
    tsum_nonneg fun k ↦ mul_nonneg (hh_nonneg k) (pow_nonneg hρ'_pos.le k)
  refine ⟨ρ', hρ'_pos, 4 * Ch, by linarith, fun j ↦ ?_⟩
  rw [coeff_majorantSolution, Finset.sum_mul]
  have hpiece_le : ∀ μ ∈ Finset.range (j + 1),
      PowerSeries.coeff j (majorantIterPiece r α h μ) * ρ' ^ j ≤
        (2 * Ch) * (1 / 2 : ℝ) ^ μ := fun μ _ ↦ by
    have hpiece_sum := (summable_majorantIterPiece_and_tsum_eq hr hρ'_pos.le hα_nonneg hh_nonneg
      hα_sum hh_sum μ).1
    have hle_tsum := hpiece_sum.le_tsum j fun k _ ↦
      mul_nonneg (coeff_majorantIterPiece_nonneg hα_nonneg hh_nonneg μ k) (pow_nonneg hρ'_pos.le k)
    have hratio : (2 : ℝ) ^ r * (∑' k : ℕ, PowerSeries.coeff k α * ρ' ^ k) *
        (∑' k : ℕ, PowerSeries.coeff k h * ρ' ^ k) ^ (r - 1) * ρ' ≤ 1 / 2 := by
      have h2r : (0 : ℝ) ≤ 2 ^ r := by positivity
      have h12 := mul_le_mul (mul_le_mul_of_nonneg_left hα_tsum h2r)
        (pow_le_pow_left₀ hH0 hh_tsum (r - 1)) (pow_nonneg hH0 _) (by positivity)
      have hcoef_le_L : (2 : ℝ) ^ r * (∑' k : ℕ, PowerSeries.coeff k α * ρ' ^ k) *
          (∑' k : ℕ, PowerSeries.coeff k h * ρ' ^ k) ^ (r - 1) ≤ L := by dsimp only [L]; linarith
      exact (mul_le_mul_of_nonneg_right hcoef_le_L hρ'_pos.le).trans hρ'_le_L
    have hratio0 : 0 ≤ (2 : ℝ) ^ r * (∑' k : ℕ, PowerSeries.coeff k α * ρ' ^ k) *
        (∑' k : ℕ, PowerSeries.coeff k h * ρ' ^ k) ^ (r - 1) * ρ' :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA0) (pow_nonneg hH0 _)) hρ'_pos.le
    exact hle_tsum.trans ((tsum_majorantIterPiece_le hr hρ'_pos.le hα_nonneg hh_nonneg
      hα_sum hh_sum μ).trans (mul_le_mul hh_tsum (pow_le_pow_left₀ hratio0 hratio μ)
        (pow_nonneg hratio0 μ) (by linarith)))
  have hgeom_sum : Summable fun μ : ℕ ↦ (2 * Ch) * (1 / 2 : ℝ) ^ μ :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * Ch)
  refine (Finset.sum_le_sum hpiece_le).trans
    ((hgeom_sum.sum_le_tsum (Finset.range (j + 1)) fun μ _ ↦ by positivity).trans ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; linarith

/-- Convergence and complex analyticity of the formal majorant power series
`majorantSolution r α h` on an open disc `Metric.ball 0 ρ'` in $\mathbb{C}$ when $1 \le r$ and
$\alpha, h$ have nonnegative geometrically bounded coefficients. -/
theorem exists_radius_summable_majorantSolution {r : ℕ} (hr : 1 ≤ r) {α h : PowerSeries ℝ}
    (hα_nonneg : ∀ k, 0 ≤ PowerSeries.coeff k α) (hh_nonneg : ∀ k, 0 ≤ PowerSeries.coeff k h)
    (hα_bound : ∃ Cα > 0, ∃ Bα > 0, ∀ k, PowerSeries.coeff k α ≤ Cα * Bα ^ k)
    (hh_bound : ∃ Ch > 0, ∃ Bh > 0, ∀ k, PowerSeries.coeff k h ≤ Ch * Bh ^ k) :
    ∃ ρ' > 0,
      (∀ z : ℂ, ‖z‖ < ρ' →
        Summable fun j : ℕ ↦ ((PowerSeries.coeff j (majorantSolution r α h) : ℝ) : ℂ) * z ^ j) ∧
      AnalyticOnNhd ℂ
        (fun z : ℂ ↦ ∑' j : ℕ, ((PowerSeries.coeff j (majorantSolution r α h) : ℝ) : ℂ) * z ^ j)
        (Metric.ball 0 ρ') := by
  obtain ⟨ρ', hρ', M, hM, hbound⟩ :=
    exists_radius_coeff_mul_pow_le_majorantSolution hr hα_nonneg hh_nonneg hα_bound hh_bound
  let c : ℕ → ℂ := fun j ↦ ((PowerSeries.coeff j (majorantSolution r α h) : ℝ) : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let ρnn : ℝ≥0 := Real.toNNReal ρ'
  have hnorm_c : ∀ j : ℕ, ‖c j‖ = PowerSeries.coeff j (majorantSolution r α h) := fun j ↦ by
    have hnonneg := coeff_majorantSolution_nonneg r hα_nonneg hh_nonneg j
    simp [c, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hp_bound : ∀ j : ℕ, ‖p j‖ * (ρnn : ℝ) ^ j ≤ M := fun j ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm, hnorm_c, Real.coe_toNNReal ρ' hρ'.le]
    exact hbound j
  have hrad : (ρnn : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound M hp_bound
  have hmem_eball : ∀ {z : ℂ}, ‖z‖ < ρ' → z ∈ Metric.eball (0 : ℂ) p.radius := fun hz ↦ by
    refine Metric.eball_subset_eball hrad ?_
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ').mpr hz
  refine ⟨ρ', hρ', fun z hz ↦ ?_, ?_⟩
  · have hsum := p.summable (hmem_eball hz)
    have happly : (fun j : ℕ ↦ p j fun _ : Fin j ↦ z) = fun j : ℕ ↦ c j * z ^ j := by
      ext j; simpa [p, smul_eq_mul] using FormalMultilinearSeries.ofScalars_apply_eq c z j
    rwa [happly] at hsum
  · have hball : Metric.ball (0 : ℂ) ρ' ⊆ Metric.eball (0 : ℂ) p.radius := fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz; exact hmem_eball hz
    have hsum_eq : (fun z : ℂ ↦ ∑' j : ℕ, c j * z ^ j) = p.sum := by
      ext z; simpa [p, FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] using
        (FormalMultilinearSeries.ofScalars_sum_eq c z).symm
    rw [hsum_eq]; exact p.analyticOnNhd.mono hball

/-- Geometric bound $v_j \le C' K'^j$ on the coefficients of `majorantSolution r α h` when
$1 \le r$ and $\alpha, h$ have nonnegative geometrically bounded coefficients. -/
theorem exists_geometric_bound_majorantSolution {r : ℕ} (hr : 1 ≤ r) {α h : PowerSeries ℝ}
    (hα_nonneg : ∀ k, 0 ≤ PowerSeries.coeff k α) (hh_nonneg : ∀ k, 0 ≤ PowerSeries.coeff k h)
    (hα_bound : ∃ Cα > 0, ∃ Bα > 0, ∀ k, PowerSeries.coeff k α ≤ Cα * Bα ^ k)
    (hh_bound : ∃ Ch > 0, ∃ Bh > 0, ∀ k, PowerSeries.coeff k h ≤ Ch * Bh ^ k) :
    ∃ C' > 0, ∃ K' > 0, ∀ j : ℕ, PowerSeries.coeff j (majorantSolution r α h) ≤ C' * K' ^ j := by
  obtain ⟨ρ', hρ', M, hM, hbound⟩ :=
    exists_radius_coeff_mul_pow_le_majorantSolution hr hα_nonneg hh_nonneg hα_bound hh_bound
  refine ⟨M, hM, ρ'⁻¹, inv_pos.mpr hρ', fun j ↦ ?_⟩
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hρ' j)]
  exact hbound j

end Papers.arxiv_2309_01702
