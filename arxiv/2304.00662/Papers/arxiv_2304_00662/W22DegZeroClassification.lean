module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Laraiedh, Sergei Silvestrov,
   "Averaging operators on $q$-deformed Witt and $q$-deformed $W(2,2)$ algebras",
   arXiv:2304.00662 (v1), https://arxiv.org/abs/2304.00662, DOI:
   https://doi.org/10.1080/00927872.2025.2460101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00662.W22ShiftedOperators

import Mathlib.Tactic

/-!
# Complete Seven-Family Degree-$0$ Averaging Classification on $\mathcal{W}^q$

This module establishes the complete necessary-and-sufficient classification
`isAveragingOp_w22DegZeroOp_iff` of homogeneous degree-$0$ averaging operators on the $q$-deformed
$W(2, 2)$ Hom-Lie algebra $\mathcal{W}^q$ over any field $K$ of characteristic zero whenever
$\forall n \in \mathbb{Z},\; [n]_q = 0 \leftrightarrow n = 0$ (which includes $q = 1$, $q = -1$,
and all non-root-of-unity parameters $q \in K^\times$). Every degree-$0$ averaging operator belongs
to one of seven explicit algebraic families `(W1)`–`(W7)` parameterized by additive subgroups
`S : AddSubgroup ℤ`, coset shifts, and linear/quadratic mode profiles.

## Main declarations

- `Papers.«arxiv-2304.00662».QDeformedWitt.indicator_addSubgroup_of_mul_eq`: subgroup-indicator
  characterization for `m ≠ n → h m * h n = h m * h (m + n)`.
- `Papers.«arxiv-2304.00662».QDeformedWitt.isAveragingOp_w22DegZeroOp_iff`: exact seven-family
  classification `(W1)`–`(W7)` of degree-$0$ averaging operators on $\mathcal{W}^q$.

## Source correspondence

- Ismail Laraiedh and Sergei Silvestrov, `arXiv:2304.00662v1`
  (`main.tex`, Section 4): Propositions `\label{prop2:q=1,-1}`
  (lines 1698–1756) and `\label{prop3:q=1,-1}` (lines 1757–1811), and Theorem
  `\label{classification 2:q-1,-1}` (lines 1813–1847), together with the generic non-root-of-unity
  regime of Theorem `\label{classification 2}` (lines 1511–1545).

- Note: Propositions `\label{prop2:q=1,-1}` and `\label{prop3:q=1,-1}` and Theorem
  `\label{classification 2:q-1,-1}` evaluate the two-variable system only at $n = 0$; solving the
  full two-variable system across all $m \neq n$ yields the seven exact families `(W1)`–`(W7)`
  proved
  in `isAveragingOp_w22DegZeroOp_iff` (see `W22Case2Classification.lean` and
  `README.md#formalization-notes` for explicit counterexamples).
-/

@[expose] public section

namespace Papers.arxiv_2304_00662

namespace QDeformedWitt

section DegZeroClassification

variable {K : Type*} [Field K]

/-! ### Complete seven-family classification `(W1)`–`(W7)` at degree $d = 0$ -/

private def W22DegZeroNeEqs (f₁ g₁ f₂ g₂ : ℤ → K) : Prop :=
  (∀ {m n : ℤ}, m ≠ n → f₁ m * f₁ n = f₁ m * f₁ (m + n) + g₁ m * f₂ (m + n)) ∧
  (∀ {m n : ℤ}, m ≠ n → f₁ m * g₁ n + g₁ m * f₁ n = f₁ m * g₁ (m + n) + g₁ m * g₂ (m + n)) ∧
  (∀ {m n : ℤ}, m ≠ n → f₁ m * f₂ n = f₁ m * f₂ (m + n)) ∧
  (∀ {m n : ℤ}, m ≠ n → f₁ m * g₂ n + g₁ m * f₂ n = f₁ m * g₂ (m + n)) ∧
  (∀ {m n : ℤ}, m ≠ n → f₂ m * f₁ n = f₂ m * f₁ (m + n) + g₂ m * f₂ (m + n)) ∧
  (∀ {m n : ℤ}, m ≠ n → f₂ m * g₁ n + g₂ m * f₁ n = f₂ m * g₁ (m + n) + g₂ m * g₂ (m + n)) ∧
  (∀ {m n : ℤ}, m ≠ n → f₂ m * f₂ n = f₂ m * f₂ (m + n)) ∧
  (∀ {m n : ℤ}, m ≠ n → f₂ m * g₂ n + g₂ m * f₂ n = f₂ m * g₂ (m + n))

private abbrev W22DegZeroClassified (f₁ g₁ f₂ g₂ : ℤ → K) : Prop :=
  (f₁ = 0 ∧ f₂ = 0 ∧ g₂ = 0) ∨ (∀ m ≠ 0, f₁ m = 0 ∧ g₁ m = 0 ∧ f₂ m = 0 ∧ g₂ m = 0) ∨
  (∃ (c b : K) (a : ℤ), c ≠ 0 ∧ a ≠ 0 ∧ (∀ m, f₁ m = if m = 0 then c else 0) ∧
    (∀ m, g₁ m = if m = a then b else 0) ∧ f₂ = 0 ∧ (∀ m, g₂ m = if m = a then c else 0)) ∨
  (∃ (c₂ a s : K) (S : AddSubgroup ℤ), c₂ ≠ 0 ∧ S ≠ ⊥ ∧
    (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) (a - s * (m : K)) 0) ∧
    (∀ m, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _)
      ((a - s * (m : K)) * (s * (m : K)) / c₂) 0) ∧
    (∀ m, f₂ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₂ 0) ∧
    (∀ m, g₂ m = @ite _ (m ∈ S) (Classical.propDecidable _) (s * (m : K)) 0)) ∨
  (∃ (c₁ b : K) (S : AddSubgroup ℤ), c₁ ≠ 0 ∧ S ≠ ⊥ ∧
    (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₁ 0) ∧
    (∀ m, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) b 0) ∧ f₂ = 0 ∧
    (∀ m, g₂ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₁ 0)) ∨
  (∃ (c₁ s : K) (S : AddSubgroup ℤ), c₁ ≠ 0 ∧ S ≠ ⊥ ∧
    (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₁ 0) ∧
    (∀ m, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) (s * (m : K)) 0) ∧ f₂ = 0 ∧ g₂ = 0) ∨
  (∃ (c₁ s b : K) (S : AddSubgroup ℤ) (a : ℤ), c₁ ≠ 0 ∧ S ≠ ⊥ ∧ a ∉ S ∧
    (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₁ 0) ∧
    (∀ m, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) (s * (m : K))
      (@ite _ (m - a ∈ S) (Classical.propDecidable _) (b - s * ((m - a : ℤ) : K)) 0)) ∧
    f₂ = 0 ∧ (∀ m, g₂ m = @ite _ (m - a ∈ S) (Classical.propDecidable _) c₁ 0))

private theorem isAveragingOp_w22DegZeroOp_iff_neEqs {q : K}
    (hbr : ∀ n : ℤ, qBracket q n = 0 ↔ n = 0) (f₁ g₁ f₂ g₂ : ℤ → K) :
    HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) (w22DegZeroOp K f₁ g₁ f₂ g₂) ↔
      W22DegZeroNeEqs f₁ g₁ f₂ g₂ := by
  have hcomm := w22Twist_comm_w22DegZeroOp q f₁ g₁ f₂ g₂
  rw [w22DegZeroOp_def] at hcomm ⊢
  rw [isAveragingOp_w22ShiftedOp_iff_scalarEqs, and_iff_right hcomm]
  have hc (A B : K) (m n : ℤ) :
      A * qBracket q (m - n) = B * qBracket q (m + 0 - n) ↔ (m ≠ n → A = B) := by
    rw [add_zero]
    exact ⟨fun h hmn ↦ mul_right_cancel₀ (fun hz ↦ hmn (sub_eq_zero.mp ((hbr _).mp hz))) h,
      fun h ↦ if hmn : m = n then by subst hmn; simp else by rw [h hmn]⟩
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨fun {m n} ↦ (hc _ _ m n).mp (h1 m n),
      fun {m n} ↦ (hc _ _ m n).mp (h2 m n), fun {m n} ↦ (hc _ _ m n).mp (h3 m n),
      fun {m n} ↦ (hc _ _ m n).mp (h4 m n), fun {m n} ↦ (hc _ _ m n).mp (h5 m n),
      fun {m n} ↦ (hc _ _ m n).mp (h6 m n), fun {m n} ↦ (hc _ _ m n).mp (h7 m n),
      fun {m n} ↦ (hc _ _ m n).mp (h8 m n)⟩,
    fun ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ ↦ ⟨fun m n ↦ (hc _ _ m n).mpr e1,
      fun m n ↦ (hc _ _ m n).mpr e2, fun m n ↦ (hc _ _ m n).mpr e3,
      fun m n ↦ (hc _ _ m n).mpr e4, fun m n ↦ (hc _ _ m n).mpr e5,
      fun m n ↦ (hc _ _ m n).mpr e6, fun m n ↦ (hc _ _ m n).mpr e7,
      fun m n ↦ (hc _ _ m n).mpr e8⟩⟩

/-- Any function `h : ℤ → K` over a domain satisfying `m ≠ n → h m * h n = h m * h (m + n)`
that is nonzero at some `m₀ ≠ 0` is a nonzero constant indicator on a nontrivial additive subgroup
`S : AddSubgroup ℤ`. -/
theorem indicator_addSubgroup_of_mul_eq {h : ℤ → K}
    (hmul : ∀ {m n : ℤ}, m ≠ n → h m * h n = h m * h (m + n))
    {m₀ : ℤ} (hm₀ : m₀ ≠ 0) (hhm₀ : h m₀ ≠ 0) :
    ∃ S : AddSubgroup ℤ, h 0 ≠ 0 ∧ m₀ ∈ S ∧ S ≠ ⊥ ∧
      ∀ k : ℤ, h k = @ite _ (k ∈ S) (Classical.propDecidable _) (h 0) 0 := by
  classical
  have hc0 : h 0 = h m₀ := mul_left_cancel₀ hhm₀ (by simpa using hmul hm₀)
  have hc : h 0 ≠ 0 := hc0.symm ▸ hhm₀
  have hval : ∀ {k : ℤ}, h k ≠ 0 → h k = h 0 := fun {k} hhk ↦
    if hk0 : k = 0 then hk0 ▸ rfl else (mul_left_cancel₀ hhk (by simpa using hmul hk0)).symm
  have hneg : ∀ {m : ℤ}, h m ≠ 0 → h (-m) ≠ 0 := fun {m} hhm ↦ by
    by_cases hm0 : m = 0
    · subst hm0; simpa using hc
    · have h1 := mul_left_cancel₀ hhm (hmul (by omega : m ≠ -m))
      rw [add_neg_cancel] at h1; exact h1.symm ▸ hc
  have hadd : ∀ {m n : ℤ}, h m ≠ 0 → h n ≠ 0 → h (m + n) ≠ 0 := fun {m n} hhm hhn ↦ by
    by_cases hmn : m = n
    · subst hmn
      by_cases hm0 : m = 0
      · subst hm0; simpa using hc
      · have h1 := mul_left_cancel₀ (hneg hhm) (hmul (by omega : -m ≠ m + m))
        rw [show -m + (m + m) = m by omega] at h1; exact h1 ▸ hhm
    · exact (mul_left_cancel₀ hhm (hmul hmn)) ▸ hhn
  let S : AddSubgroup ℤ :=
    { carrier := {k : ℤ | h k ≠ 0}, zero_mem' := hc, add_mem' := @hadd, neg_mem' := @hneg }
  have hm₀S : m₀ ∈ S := hhm₀
  refine ⟨S, hc, hm₀S, fun hbot ↦ hm₀ (AddSubgroup.mem_bot.mp (hbot ▸ hm₀S)), fun k ↦ ?_⟩
  by_cases hk : k ∈ S
  · simp only [hk, ↓reduceIte]; exact hval hk
  · simp only [hk, ↓reduceIte]; exact not_not.mp hk

private lemma additive_on_addSubgroup_eq_mul_cast [CharZero K] {S : AddSubgroup ℤ}
    {m₀ : ℤ} (hm₀S : m₀ ∈ S) (hm₀ : m₀ ≠ 0) {g : ℤ → K}
    (hadd_ne : ∀ {m n : ℤ}, m ∈ S → n ∈ S → m ≠ n → g (m + n) = g m + g n) :
    ∀ m ∈ S, g m = (g m₀ / (m₀ : K)) * (m : K) := by
  have hg0 : g 0 = 0 := by
    have h1 := hadd_ne hm₀S S.zero_mem hm₀; rw [add_zero] at h1; linear_combination -h1
  have hg_neg : ∀ {m : ℤ}, m ∈ S → g (-m) = -g m := fun {m} hmS ↦ by
    by_cases hm0 : m = 0
    · subst hm0; simp [hg0]
    · have h1 := hadd_ne hmS (S.neg_mem hmS) (by omega)
      rw [add_neg_cancel, hg0] at h1; linear_combination -h1
  have hadd : ∀ {m n : ℤ}, m ∈ S → n ∈ S → g (m + n) = g m + g n := fun {m n} hmS hnS ↦ by
    by_cases hmn : m = n
    · subst hmn
      by_cases hm0 : m = 0
      · subst hm0; simp [hg0]
      · have h1 := hadd_ne (S.neg_mem hmS) (S.add_mem hmS hmS) (by omega)
        rw [show -m + (m + m) = m by omega, hg_neg hmS] at h1; linear_combination -h1
    · exact hadd_ne hmS hnS hmn
  have hnat : ∀ (k : ℕ) {x : ℤ}, x ∈ S → g ((k : ℤ) * x) = (k : K) * g x ∧ (k : ℤ) * x ∈ S := by
    intro k; induction k with
    | zero => intro x _; exact ⟨by simp [hg0], by simp [S.zero_mem]⟩
    | succ k ih =>
      intro x hx; obtain ⟨ihg, ihS⟩ := ih hx
      have hmul : ((k + 1 : ℕ) : ℤ) * x = (k : ℤ) * x + x := by push_cast; ring
      exact ⟨by rw [hmul, hadd ihS hx, ihg]; push_cast; ring, hmul ▸ S.add_mem ihS hx⟩
  have hint : ∀ (z : ℤ) {x : ℤ}, x ∈ S → g (z * x) = (z : K) * g x := fun z {x} hx ↦ by
    rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
    · simpa using (hnat k hx).1
    · rw [show -(k : ℤ) * x = -((k : ℤ) * x) by ring, hg_neg (hnat k hx).2, (hnat k hx).1]
      push_cast; ring
  intro m hmS
  have heq : (m₀ : K) * g m = (m : K) * g m₀ :=
    (hint m₀ hmS).symm.trans (mul_comm m m₀ ▸ hint m hm₀S)
  rw [div_mul_eq_mul_div, eq_div_iff (Int.cast_ne_zero.mpr hm₀)]; linear_combination heq

private lemma degZero_case_f₂_ne [CharZero K] {f₁ g₁ f₂ g₂ : ℤ → K}
    (he : W22DegZeroNeEqs f₁ g₁ f₂ g₂) {m₀ : ℤ} (hm₀ : m₀ ≠ 0) (hfm₀ : f₂ m₀ ≠ 0) :
    W22DegZeroClassified f₁ g₁ f₂ g₂ := by
  classical
  rcases he with ⟨he1, -, he3, he4, he5, he6, he7, he8⟩
  obtain ⟨S, hc₂, hm₀S, hSbot, hf₂_eq⟩ := indicator_addSubgroup_of_mul_eq he7 hm₀ hfm₀
  set c₂ := f₂ 0
  have hg₂_out : ∀ k : ℤ, k ∉ S → g₂ k = 0 := fun k hkS ↦ by
    have h := he8 (by rintro rfl; exact hkS S.zero_mem : k ≠ 0)
    simp only [hf₂_eq k, hkS, ↓reduceIte, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hc₂
  have hg₂_add : ∀ {m n : ℤ}, m ∈ S → n ∈ S → m ≠ n → g₂ (m + n) = g₂ m + g₂ n :=
      fun {m n} hmS hnS hmn ↦ by
    have h := he8 hmn; simp only [hf₂_eq m, hmS, hf₂_eq n, hnS, ↓reduceIte] at h
    exact mul_left_cancel₀ hc₂ (by linear_combination -h)
  set s := g₂ m₀ / (m₀ : K)
  have hg₂_in : ∀ k ∈ S, g₂ k = s * (k : K) :=
    additive_on_addSubgroup_eq_mul_cast hm₀S hm₀ hg₂_add
  have hg₂_eq : ∀ k : ℤ, g₂ k = if k ∈ S then s * (k : K) else 0 := fun k ↦ by
    by_cases hk : k ∈ S <;> simp [hk, hg₂_in, hg₂_out]
  set a := f₁ 0
  have hf₁_eq : ∀ k : ℤ, f₁ k = if k ∈ S then a - s * (k : K) else 0 := fun k ↦ by
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceIte]
      by_cases hk0 : k = 0
      · subst hk0; simp [a]
      · have h := he5 hk0; simp only [add_zero, hf₂_eq k, hk, ↓reduceIte, hg₂_in k hk] at h
        exact mul_left_cancel₀ hc₂ (by linear_combination -h)
    · simp only [hk, ↓reduceIte]
      have h := he3 (by rintro rfl; exact hk S.zero_mem : k ≠ 0)
      simp only [add_zero, hf₂_eq k, hk, ↓reduceIte, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hc₂
  have hg₁_eq :
      ∀ k : ℤ, g₁ k = if k ∈ S then (a - s * (k : K)) * (s * (k : K)) / c₂ else 0 := fun k ↦ by
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceIte]
      by_cases hk0 : k = 0
      · subst hk0; simp only [Int.cast_zero, mul_zero]
        have h1 : f₁ m₀ * a = f₁ m₀ * f₁ (m₀ + 0) + g₁ m₀ * f₂ (m₀ + 0) := he1 hm₀
        have h6 : f₂ m₀ * g₁ 0 + g₂ m₀ * a = f₂ m₀ * g₁ (m₀ + 0) + g₂ m₀ * g₂ (m₀ + 0) := he6 hm₀
        simp only [add_zero, hf₁_eq m₀, hf₂_eq m₀, hm₀S, ↓reduceIte, hg₂_in m₀ hm₀S] at h1 h6
        exact mul_left_cancel₀ hc₂ (by linear_combination h6 - h1)
      · have h1 : f₁ k * a = f₁ k * f₁ (k + 0) + g₁ k * f₂ (k + 0) := he1 hk0
        simp only [add_zero, hf₁_eq k, hf₂_eq k, hk, ↓reduceIte] at h1
        rw [eq_div_iff hc₂]; linear_combination -h1
    · simp only [hk, ↓reduceIte]
      have h := he4 (by rintro rfl; exact hk S.zero_mem : k ≠ 0)
      simp only [add_zero, hf₁_eq k, hk, ↓reduceIte, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hc₂
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₂, a, s, S, hc₂, hSbot, hf₁_eq, hg₁_eq, hf₂_eq, hg₂_eq⟩)))

private lemma degZero_case_f₂_zero_f₁_ne [CharZero K] {f₁ g₁ f₂ g₂ : ℤ → K}
    (he : W22DegZeroNeEqs f₁ g₁ f₂ g₂) (hf₂_zero : f₂ = 0) {m₁ : ℤ} (hm₁ : m₁ ≠ 0)
    (hfm₁ : f₁ m₁ ≠ 0) : W22DegZeroClassified f₁ g₁ f₂ g₂ := by
  classical
  rcases he with ⟨he1, he2, -, he4, -, he6, -, -⟩
  have hf₂_at (m : ℤ) : f₂ m = 0 := congrFun hf₂_zero m
  have hc1 : ∀ {m n : ℤ}, m ≠ n → f₁ m * f₁ n = f₁ m * f₁ (m + n) := fun hmn ↦ by
    simpa [hf₂_at] using he1 hmn
  obtain ⟨S, hc₁, hm₁S, hSbot, hf₁_eq⟩ := indicator_addSubgroup_of_mul_eq hc1 hm₁ hfm₁
  set c₁ := f₁ 0
  have hg₂_per : ∀ m ∈ S, ∀ n : ℤ, g₂ (m + n) = g₂ n := fun m hmS n ↦ by
    by_cases hmn : m = n
    · subst hmn
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have h := he4 (by omega : -m ≠ m + m)
        simp only [hf₂_at, mul_zero, add_zero, hf₁_eq (-m), S.neg_mem hmS, ↓reduceIte] at h
        rw [show -m + (m + m) = m by omega] at h; exact mul_left_cancel₀ hc₁ h
    · have h := he4 hmn
      simp only [hf₂_at, mul_zero, add_zero, hf₁_eq m, hmS, ↓reduceIte] at h
      exact (mul_left_cancel₀ hc₁ h).symm
  have hg₁_off {k : ℤ} (hkS : k ∉ S) (hgk : g₂ k = 0) : g₁ k = 0 := by
    have h := he2 (by rintro rfl; exact hkS S.zero_mem : k ≠ 0)
    simp only [add_zero, hf₁_eq k, hkS, hgk, ↓reduceIte, zero_mul, zero_add, mul_zero,
      add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hc₁
  have hg₁_lin (hg₂S : ∀ x ∈ S, g₂ x = 0) : ∀ m ∈ S, g₁ m = (g₁ m₁ / (m₁ : K)) * (m : K) := by
    refine additive_on_addSubgroup_eq_mul_cast hm₁S hm₁ fun {m n} hmS hnS hmn ↦ ?_
    have h := he2 hmn
    simp only [hf₁_eq m, hmS, hf₁_eq n, hnS, hg₂S (m + n) (S.add_mem hmS hnS), ↓reduceIte,
      mul_zero, add_zero] at h
    exact mul_left_cancel₀ hc₁ (by linear_combination -h)
  by_cases hg₂_ex : ∃ a : ℤ, g₂ a ≠ 0
  · rcases hg₂_ex with ⟨a, hga⟩
    have hg₂_coset : ∀ k : ℤ, g₂ k = if k - a ∈ S then c₁ else 0 := by
      have hga_val : g₂ a = c₁ := by
        obtain ⟨s₀, hs₀S, has₀⟩ : ∃ s₀ ∈ S, a ≠ s₀ :=
          if ha0 : a = 0 then ⟨m₁, hm₁S, ha0 ▸ hm₁.symm⟩ else ⟨0, S.zero_mem, ha0⟩
        have h := he6 has₀
        simp only [hf₂_at, zero_mul, zero_add, hf₁_eq s₀, hs₀S, ↓reduceIte] at h
        rw [add_comm a s₀, hg₂_per s₀ hs₀S a] at h; exact (mul_left_cancel₀ hga h).symm
      intro k; by_cases hka : k - a ∈ S
      · simp only [hka, ↓reduceIte]
        rw [← show (k - a) + a = k by omega, hg₂_per (k - a) hka a, hga_val]
      · simp only [hka, ↓reduceIte]
        obtain ⟨s₁, hs₁S, has₁⟩ : ∃ s₁ ∈ S, a ≠ k - a + s₁ :=
          if ha0 : a = k - a + 0 then ⟨m₁, hm₁S, by omega⟩ else ⟨0, S.zero_mem, ha0⟩
        have hnS : k - a + s₁ ∉ S := fun hmem ↦ hka (by simpa using S.sub_mem hmem hs₁S)
        have h := he6 has₁
        simp only [hf₂_at, zero_mul, zero_add, hf₁_eq, hnS, ↓reduceIte, mul_zero] at h
        rw [show a + (k - a + s₁) = s₁ + k by omega, hg₂_per s₁ hs₁S k, hga_val] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hc₁
    by_cases haS : a ∈ S
    · have hg₂_eq : ∀ k : ℤ, g₂ k = if k ∈ S then c₁ else 0 := fun k ↦ by
        have hiff : k - a ∈ S ↔ k ∈ S :=
          ⟨fun h ↦ by simpa using S.add_mem h haS, fun h ↦ S.sub_mem h haS⟩
        simp [hg₂_coset k, hiff]
      have hg₁_eq : ∀ k : ℤ, g₁ k = if k ∈ S then g₁ 0 else 0 := fun k ↦ by
        by_cases hk : k ∈ S
        · simp only [hk, ↓reduceIte]
          by_cases hk0 : k = 0
          · subst hk0; rfl
          · have h := he2 (by omega : -k ≠ k)
            simp only [neg_add_cancel, hf₁_eq (-k), S.neg_mem hk, hf₁_eq k, hk, hg₂_eq 0,
              S.zero_mem, ↓reduceIte] at h
            exact mul_left_cancel₀ hc₁ (by linear_combination h)
        · simp only [hk, ↓reduceIte]; exact hg₁_off hk (by simp [hg₂_eq k, hk])
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c₁, g₁ 0, S, hc₁, hSbot, hf₁_eq, hg₁_eq,
        hf₂_zero, hg₂_eq⟩))))
    · set s := g₁ m₁ / (m₁ : K)
      have hg₁_in : ∀ m ∈ S, g₁ m = s * (m : K) := hg₁_lin fun x hxS ↦ by
        have hxa : x - a ∉ S := fun hmem ↦ haS ((by omega : x - (x - a) = a) ▸ S.sub_mem hxS hmem)
        simp [hg₂_coset x, hxa]
      have hg₁_eq : ∀ k : ℤ, g₁ k = if k ∈ S then s * (k : K)
          else if k - a ∈ S then g₁ a - s * ((k - a : ℤ) : K) else 0 := fun k ↦ by
        by_cases hkS : k ∈ S
        · simp only [hkS, ↓reduceIte, hg₁_in k hkS]
        · simp only [hkS, ↓reduceIte]
          by_cases hka : k - a ∈ S
          · simp only [hka, ↓reduceIte]
            by_cases hka0 : k - a = 0
            · rw [show k = a by omega]; simp
            · have h := he2 (fun h : k - a = a ↦ haS (h ▸ hka))
              simp only [show k - a + a = k by omega, hf₁_eq (k - a), hka, hg₁_in (k - a) hka,
                hf₁_eq a, haS, hg₂_coset k, ↓reduceIte, mul_zero, add_zero] at h
              exact mul_left_cancel₀ hc₁ (by linear_combination -h)
          · simp only [hka, ↓reduceIte]; exact hg₁_off hkS (by simp [hg₂_coset k, hka])
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c₁, s, g₁ a, S, a, hc₁, hSbot, haS,
        hf₁_eq, hg₁_eq, hf₂_zero, hg₂_coset⟩)))))
  · push Not at hg₂_ex
    set s := g₁ m₁ / (m₁ : K)
    have hg₁_in : ∀ m ∈ S, g₁ m = s * (m : K) := hg₁_lin fun x _ ↦ hg₂_ex x
    have hg₁_eq : ∀ k : ℤ, g₁ k = if k ∈ S then s * (k : K) else 0 := fun k ↦
      if hk : k ∈ S then by simp [hk, hg₁_in k hk] else by simp [hk, hg₁_off hk (hg₂_ex k)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c₁, s, S, hc₁, hSbot, hf₁_eq, hg₁_eq,
      hf₂_zero, funext hg₂_ex⟩)))))

private lemma degZero_case_f₂_zero_f₁_zero {f₁ g₁ f₂ g₂ : ℤ → K}
    (he : W22DegZeroNeEqs f₁ g₁ f₂ g₂) (hf₂_zero : f₂ = 0) (hf₁_ex : ∀ m ≠ 0, f₁ m = 0) :
    W22DegZeroClassified f₁ g₁ f₂ g₂ := by
  rcases he with ⟨-, he2, -, -, -, he6, -, -⟩
  have hf₂_at (m : ℤ) : f₂ m = 0 := congrFun hf₂_zero m
  by_cases hf₁0 : f₁ 0 = 0
  · have hf₁_zero : f₁ = 0 := funext fun m ↦ if hm : m = 0 then hm ▸ hf₁0 else hf₁_ex m hm
    have hf₁_at (m : ℤ) : f₁ m = 0 := congrFun hf₁_zero m
    have hg₂_ne : ∀ m ≠ 0, g₂ m = 0 := fun m hm ↦ by
      have h := he6 hm
      simp only [add_zero, hf₂_at, hf₁_at, zero_mul, mul_zero, add_zero, zero_add] at h
      exact mul_self_eq_zero.mp h.symm
    by_cases hg₂0 : g₂ 0 = 0
    · exact Or.inl ⟨hf₁_zero, hf₂_zero,
        funext fun m ↦ if hm : m = 0 then hm ▸ hg₂0 else hg₂_ne m hm⟩
    · refine Or.inr (Or.inl fun m hm ↦ ⟨hf₁_at m, ?_, hf₂_at m, hg₂_ne m hm⟩)
      have h := he2 (by omega : m ≠ -m)
      simp only [add_neg_cancel, hf₁_at, zero_mul, mul_zero, add_zero, zero_add] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hg₂0
  · set c := f₁ 0
    have hf₁_eq : ∀ k : ℤ, f₁ k = if k = 0 then c else 0 := fun k ↦
      if hk : k = 0 then by subst hk; simp [c] else by simp [hk, hf₁_ex k hk]
    by_cases hg₂_ex : ∃ a : ℤ, a ≠ 0 ∧ g₂ a ≠ 0
    · rcases hg₂_ex with ⟨a, ha0, hga⟩
      have hg₂_dodge : ∀ {x k : ℤ}, x ≠ 0 → g₂ x ≠ 0 → k ≠ x → k ≠ 2 * x → g₂ k = 0 :=
          fun {x k} _ hgx hkx hk2x ↦ by
        have h := he6 (by omega : x ≠ k - x)
        simp only [show x + (k - x) = k by omega, hf₂_at, zero_mul, zero_add,
          hf₁_ex (k - x) (by omega), mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hgx
      have hga_val : g₂ a = c := by
        have h := he6 ha0; simp only [add_zero, hf₂_at, zero_mul, zero_add] at h
        exact (mul_left_cancel₀ hga h).symm
      have hg₂_2a : g₂ (2 * a) = 0 := by
        by_contra hg2a; exact hga (hg₂_dodge (by omega) hg2a (by omega) (by omega))
      have hg₂_eq : ∀ k : ℤ, g₂ k = if k = a then c else 0 := fun k ↦
        if hka : k = a then by subst hka; simp [hga_val]
        else if hk2a : k = 2 * a then by subst hk2a; simp [hka, hg₂_2a]
        else by simp [hka, hg₂_dodge ha0 hga hka hk2a]
      have hg₁_eq : ∀ k : ℤ, g₁ k = if k = a then g₁ a else 0 := fun k ↦ by
        by_cases hka : k = a
        · subst hka; simp
        · simp only [hka, ↓reduceIte]
          by_cases hk0 : k = 0
          · subst hk0; have h := he2 ha0.symm
            simp only [zero_add, hf₁_ex a ha0, mul_zero, hg₂_eq a, ↓reduceIte] at h
            exact (mul_eq_zero.mp (by linear_combination -h : g₁ 0 * c = 0)).resolve_right hf₁0
          · have h := he2 hk0
            simp only [add_zero, hf₁_ex k hk0, hg₂_eq k, hka, ↓reduceIte, zero_mul, zero_add,
              mul_zero, add_zero] at h
            exact (mul_eq_zero.mp h).resolve_right hf₁0
      exact Or.inr (Or.inr (Or.inl ⟨c, g₁ a, a, hf₁0, ha0, hf₁_eq, hg₁_eq, hf₂_zero, hg₂_eq⟩))
    · push Not at hg₂_ex
      refine Or.inr (Or.inl fun m hm ↦ ⟨hf₁_ex m hm, ?_, hf₂_at m, hg₂_ex m hm⟩)
      have h := he2 hm
      simp only [add_zero, hf₁_ex m hm, hg₂_ex m hm, zero_mul, zero_add, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hf₁0

private lemma degZero_neEqs_of_classified {f₁ g₁ f₂ g₂ : ℤ → K}
    (hC : W22DegZeroClassified f₁ g₁ f₂ g₂) : W22DegZeroNeEqs f₁ g₁ f₂ g₂ := by
  classical
  have hS_iff (S : AddSubgroup ℤ) (m n : ℤ) (hm : m ∈ S) : m + n ∈ S ↔ n ∈ S :=
    ⟨fun hmn ↦ by simpa using S.sub_mem hmn hm, fun hn ↦ S.add_mem hm hn⟩
  rcases hC with ⟨rfl, rfl, rfl⟩ | hW2 | ⟨c, b, a, _, ha, hf₁, hg₁, rfl, hg₂⟩ |
    ⟨c₂, a, s, S, hc₂, _, hf₁, hg₁, hf₂, hg₂⟩ | ⟨c₁, b, S, _, _, hf₁, hg₁, rfl, hg₂⟩ |
    ⟨c₁, s, S, _, _, hf₁, hg₁, rfl, rfl⟩ | ⟨c₁, s, b, S, a, _, _, haS, hf₁, hg₁, rfl, hg₂⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ _ _ <;> simp
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro m n hmn
    all_goals
      by_cases hm0 : m = 0
      · subst hm0; obtain ⟨hf₁n, hg₁n, hf₂n, hg₂n⟩ := hW2 n hmn.symm
        simp [hf₁n, hg₁n, hf₂n, hg₂n]
      · obtain ⟨hf₁m, hg₁m, hf₂m, hg₂m⟩ := hW2 m hm0; simp [hf₁m, hg₁m, hf₂m, hg₂m]
  · refine ⟨fun {m n} hmn ↦ ?_, fun {m n} hmn ↦ ?_, fun _ ↦ by simp, fun {m n} _ ↦ ?_,
      fun _ ↦ by simp, fun {m n} _ ↦ ?_, fun _ ↦ by simp, fun _ ↦ by simp⟩
    · simp only [hf₁]; by_cases hm0 : m = 0
      · subst hm0; simp [hmn.symm]
      · simp [hm0]
    · simp only [hf₁, hg₁, hg₂]; by_cases hm0 : m = 0
      · subst hm0; simp [ha.symm, hmn.symm]
      · by_cases hma : m = a
        · subst hma; simp [hm0, show m + n = m ↔ n = 0 by omega]
        · simp [hm0, hma]
    · simp only [hf₁, hg₂, Pi.zero_apply, mul_zero, add_zero]; by_cases hm0 : m = 0 <;> simp [hm0]
    · simp only [hf₁, hg₂, Pi.zero_apply, zero_mul, zero_add]
      by_cases hma : m = a
      · subst hma; simp [show m + n = m ↔ n = 0 by omega]
      · simp [hma]
  · refine ⟨fun {m n} _ ↦ ?_, fun {m n} _ ↦ ?_,
      fun {m n} _ ↦ by by_cases hm : m ∈ S <;> simp [hf₁, hf₂, hm, hS_iff S m n],
      fun {m n} _ ↦ ?_, fun {m n} _ ↦ ?_, fun {m n} _ ↦ ?_,
      fun {m n} _ ↦ by by_cases hm : m ∈ S <;> simp [hf₂, hm, hS_iff S m n],
      fun {m n} _ ↦ ?_⟩
    all_goals
      simp only [hf₁, hg₁, hf₂, hg₂]
      by_cases hm : m ∈ S
      · by_cases hn : n ∈ S
        · have hmn : m + n ∈ S := (hS_iff S m n hm).mpr hn
          simp only [hm, hn, hmn, ↓reduceIte, Int.cast_add]; field_simp [hc₂]; ring
        · have hmn : m + n ∉ S := fun h ↦ hn ((hS_iff S m n hm).mp h); simp [hm, hn, hmn]
      · simp [hm]
  · refine ⟨fun {m n} _ ↦ ?_, fun {m n} _ ↦ ?_, fun _ ↦ by simp, fun {m n} _ ↦ ?_,
      fun _ ↦ by simp, fun {m n} _ ↦ ?_, fun _ ↦ by simp, fun _ ↦ by simp⟩
    all_goals
      simp only [hf₁, hg₁, hg₂, Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add]
      by_cases hm : m ∈ S
      · by_cases hn : n ∈ S
        · simp [hm, hn, (hS_iff S m n hm).mpr hn]
        · have hmn : m + n ∉ S := fun h ↦ hn ((hS_iff S m n hm).mp h); simp [hm, hn, hmn]
      · simp [hm]
  · refine ⟨fun {m n} _ ↦ ?_, fun {m n} _ ↦ ?_, fun _ ↦ by simp, fun _ ↦ by simp,
      fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
    · simp only [hf₁, Pi.zero_apply, mul_zero, add_zero]
      by_cases hm : m ∈ S <;> simp [hm, hS_iff S m n]
    · simp only [hf₁, hg₁, Pi.zero_apply, mul_zero, add_zero]
      by_cases hm : m ∈ S
      · by_cases hn : n ∈ S
        · have hmn : m + n ∈ S := (hS_iff S m n hm).mpr hn
          simp only [hm, hn, hmn, ↓reduceIte, Int.cast_add]; ring
        · have hmn : m + n ∉ S := fun h ↦ hn ((hS_iff S m n hm).mp h); simp [hm, hn, hmn]
      · simp [hm]
  · have hdisj (k : ℤ) (hk : k ∈ S) : k - a ∉ S := fun hka ↦
      haS ((by omega : k - (k - a) = a) ▸ S.sub_mem hk hka)
    have hcos_L (m n : ℤ) (hm : m ∈ S) : m + n - a ∈ S ↔ n - a ∈ S := by
      rw [show m + n - a = m + (n - a) by omega]; exact hS_iff S m (n - a) hm
    have hcos_R (m n : ℤ) (hma : m - a ∈ S) : m + n - a ∈ S ↔ n ∈ S := by
      rw [show m + n - a = (m - a) + n by omega]; exact hS_iff S (m - a) n hma
    refine ⟨fun {m n} _ ↦ ?_, fun {m n} _ ↦ ?_, fun _ ↦ by simp, fun {m n} _ ↦ ?_,
      fun _ ↦ by simp, fun {m n} _ ↦ ?_, fun _ ↦ by simp, fun _ ↦ by simp⟩
    · simp only [hf₁, Pi.zero_apply, mul_zero, add_zero]
      by_cases hm : m ∈ S <;> simp [hm, hS_iff S m n]
    · simp only [hf₁, hg₁, hg₂]
      by_cases hm : m ∈ S
      · by_cases hn : n ∈ S
        · have hmn : m + n ∈ S := S.add_mem hm hn
          simp only [hm, hn, hmn, hdisj (m + n) hmn, ↓reduceIte, Int.cast_add, mul_zero, add_zero]
          ring
        · have hmn : m + n ∉ S := fun h ↦ hn ((hS_iff S m n hm).mp h)
          by_cases hna : n - a ∈ S
          · have hmna : m + n - a ∈ S := (hcos_L m n hm).mpr hna
            have hcast : ((m + n - a : ℤ) : K) = (m : K) + ((n - a : ℤ) : K) := by
              rw [show m + n - a = m + (n - a) by omega, Int.cast_add]
            simp only [hm, hn, hna, hmn, hmna, ↓reduceIte, hcast, mul_zero, add_zero]; ring
          · have hmna : m + n - a ∉ S := fun h ↦ hna ((hcos_L m n hm).mp h)
            simp [hm, hn, hna, hmn, hmna]
      · by_cases hma : m - a ∈ S <;> simp [hm, hma, hcos_R m n]
    · simp only [hf₁, hg₂, Pi.zero_apply, mul_zero, add_zero]
      by_cases hm : m ∈ S <;> simp [hm, hcos_L m n]
    · simp only [hf₁, hg₂, Pi.zero_apply, zero_mul, zero_add]
      by_cases hma : m - a ∈ S <;> simp [hma, hcos_R m n]

/-- Complete classification of homogeneous degree-$0$ averaging operators
`w22DegZeroOp K f₁ g₁ f₂ g₂` on $\mathcal{W}^q$ over any field $K$ of characteristic zero whenever
$\forall n \in \mathbb{Z},\; [n]_q = 0 \leftrightarrow n = 0$: `w22DegZeroOp K f₁ g₁ f₂ g₂` is an
averaging operator iff $(f_1, g_1, f_2, g_2)$ belongs to one of the seven families `(W1)`–`(W7)`. -/
theorem isAveragingOp_w22DegZeroOp_iff [CharZero K] {q : K}
    (hbr : ∀ n : ℤ, qBracket q n = 0 ↔ n = 0) (f₁ g₁ f₂ g₂ : ℤ → K) :
    HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) (w22DegZeroOp K f₁ g₁ f₂ g₂) ↔
      (f₁ = 0 ∧ f₂ = 0 ∧ g₂ = 0) ∨
      (∀ m ≠ 0, f₁ m = 0 ∧ g₁ m = 0 ∧ f₂ m = 0 ∧ g₂ m = 0) ∨
      (∃ (c b : K) (a : ℤ), c ≠ 0 ∧ a ≠ 0 ∧ (∀ m, f₁ m = if m = 0 then c else 0) ∧
        (∀ m, g₁ m = if m = a then b else 0) ∧ f₂ = 0 ∧ (∀ m, g₂ m = if m = a then c else 0)) ∨
      (∃ (c₂ a s : K) (S : AddSubgroup ℤ), c₂ ≠ 0 ∧ S ≠ ⊥ ∧
        (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) (a - s * (m : K)) 0) ∧
        (∀ m, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _)
          ((a - s * (m : K)) * (s * (m : K)) / c₂) 0) ∧
        (∀ m, f₂ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₂ 0) ∧
        (∀ m, g₂ m = @ite _ (m ∈ S) (Classical.propDecidable _) (s * (m : K)) 0)) ∨
      (∃ (c₁ b : K) (S : AddSubgroup ℤ), c₁ ≠ 0 ∧ S ≠ ⊥ ∧
        (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₁ 0) ∧
        (∀ m, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) b 0) ∧ f₂ = 0 ∧
        (∀ m, g₂ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₁ 0)) ∨
      (∃ (c₁ s : K) (S : AddSubgroup ℤ), c₁ ≠ 0 ∧ S ≠ ⊥ ∧
        (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₁ 0) ∧
        (∀ m, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) (s * (m : K)) 0) ∧
        f₂ = 0 ∧ g₂ = 0) ∨
      (∃ (c₁ s b : K) (S : AddSubgroup ℤ) (a : ℤ), c₁ ≠ 0 ∧ S ≠ ⊥ ∧ a ∉ S ∧
        (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₁ 0) ∧
        (∀ m, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) (s * (m : K))
          (@ite _ (m - a ∈ S) (Classical.propDecidable _) (b - s * ((m - a : ℤ) : K)) 0)) ∧
        f₂ = 0 ∧ (∀ m, g₂ m = @ite _ (m - a ∈ S) (Classical.propDecidable _) c₁ 0)) := by
  rw [isAveragingOp_w22DegZeroOp_iff_neEqs hbr]
  refine ⟨fun he ↦ ?_, degZero_neEqs_of_classified⟩
  by_cases hf₂_ex : ∃ m₀ : ℤ, m₀ ≠ 0 ∧ f₂ m₀ ≠ 0
  · rcases hf₂_ex with ⟨m₀, hm₀, hfm₀⟩; exact degZero_case_f₂_ne he hm₀ hfm₀
  · push Not at hf₂_ex
    by_cases hf₂0 : f₂ 0 ≠ 0
    · refine Or.inr (Or.inl fun m hm ↦ ?_)
      rcases he with ⟨-, -, he3, he4, -, -, -, he8⟩
      have hf₂m : f₂ m = 0 := hf₂_ex m hm
      have hf₁m : f₁ m = 0 := (mul_eq_zero.mp
        (by simpa [hf₂m] using he3 hm : f₁ m * f₂ 0 = 0)).resolve_right hf₂0
      have hg₂m : g₂ m = 0 := (mul_eq_zero.mp
        (by simpa [hf₂m] using he8 hm : g₂ m * f₂ 0 = 0)).resolve_right hf₂0
      have hg₁m : g₁ m = 0 := (mul_eq_zero.mp
        (by simpa [hf₁m, hf₂m] using he4 hm : g₁ m * f₂ 0 = 0)).resolve_right hf₂0
      exact ⟨hf₁m, hg₁m, hf₂m, hg₂m⟩
    · push Not at hf₂0
      have hf₂_zero : f₂ = 0 := funext fun m ↦ if hm : m = 0 then hm ▸ hf₂0 else hf₂_ex m hm
      by_cases hf₁_ex : ∃ m₁ : ℤ, m₁ ≠ 0 ∧ f₁ m₁ ≠ 0
      · rcases hf₁_ex with ⟨m₁, hm₁, hfm₁⟩
        exact degZero_case_f₂_zero_f₁_ne he hf₂_zero hm₁ hfm₁
      · push Not at hf₁_ex; exact degZero_case_f₂_zero_f₁_zero he hf₂_zero hf₁_ex


end DegZeroClassification

end QDeformedWitt

end Papers.arxiv_2304_00662
