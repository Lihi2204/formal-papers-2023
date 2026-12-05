module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Palash Sarkar, "Counting
   unate and balanced monotone Boolean functions", arXiv:2304.14069 (v1),
   https://arxiv.org/abs/2304.14069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14069.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic

import Papers.arxiv_2304_14069.Concatenation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat

/-!
# Binomial Transform Decomposition and Monotone-to-Unate Reduction

Formalizes Propositions 1 and 2, Equation (4), the count reduction formulas of Subsection 3.2, and
small-$n$ checks from Biswas and Sarkar (`arXiv:2304.14069v1`).

## Main declarations

- `Papers.arxiv_2304_14069.extendWithFalse`,
  `Papers.arxiv_2304_14069.isNonDegenerate_restrictToPivotal`,
  `Papers.arxiv_2304_14069.pivotalCoords_comp_orderEmbOfFin`,
  `Papers.arxiv_2304_14069.propDecompositionEquiv`: pivotal-coordinate decomposition bijection.
- `Papers.arxiv_2304_14069.propCount_eq_sum_binomial`,
  `Papers.arxiv_2304_14069.binomial_inversion_int`,
  `Papers.arxiv_2304_14069.binomial_inversion_nat`,
  `Papers.arxiv_2304_14069.ndPropCount_eq_alternating_sum`,
  `Papers.arxiv_2304_14069.prop_nd_requires_dummy_invariance`: finite binomial transform and
  inversion with dummy-invariance witness.
- `Papers.arxiv_2304_14069.countA_eq`, `Papers.arxiv_2304_14069.ndCountA_eq`,
  `Papers.arxiv_2304_14069.countB_zero`, `Papers.arxiv_2304_14069.countB_eq_choose`,
  `Papers.arxiv_2304_14069.ndCountB_eq`,
  `Papers.arxiv_2304_14069.eqn_all_bal_zero_discrepancy`: explicit counts for all and balanced
  Boolean functions.
- `Papers.arxiv_2304_14069.Monotone.isUnate_xorShift`,
  `Papers.arxiv_2304_14069.xorShift_inj_on_iff`,
  `Papers.arxiv_2304_14069.ndMonotoneXorEquiv`,
  `Papers.arxiv_2304_14069.ndBalancedMonotoneXorEquiv`,
  `Papers.arxiv_2304_14069.ndCountU_eq`, `Papers.arxiv_2304_14069.ndCountBU_eq`,
  `Papers.arxiv_2304_14069.countU_le`, `Papers.arxiv_2304_14069.countBU_le`: monotone-to-unate
  XOR bijection, exact non-degenerate identities, and upper bounds.
- `Papers.arxiv_2304_14069.countU_eq_reduction`,
  `Papers.arxiv_2304_14069.countU_eq_sum_countM`,
  `Papers.arxiv_2304_14069.ndCountU_eq_sum_countM`,
  `Papers.arxiv_2304_14069.countBU_eq_reduction`,
  `Papers.arxiv_2304_14069.countBU_eq_sum_countBM`,
  `Papers.arxiv_2304_14069.ndCountBU_eq_sum_countBM`,
  `Papers.arxiv_2304_14069.unate_small_counts`: unate and balanced-unate count reductions and
  low-arity verifications ($n \le 2$).

## Source correspondence

`main.tex` (`arXiv:2304.14069v1`):

- Proposition 1, Equations (2)–(3) (`main.tex:272-284`):
  `extendWithFalse`, `isNonDegenerate_restrictToPivotal`, `pivotalCoords_comp_orderEmbOfFin`,
  `propDecompositionEquiv`, `propCount_eq_sum_binomial`, `binomial_inversion_int`,
  `binomial_inversion_nat`, `ndPropCount_eq_alternating_sum`, `prop_nd_requires_dummy_invariance`.
- Equation (4) (`main.tex:291-297`): `countA_eq`, `ndCountA_eq`,
  `countB_zero`, `countB_eq_choose`, `ndCountB_eq`, `eqn_all_bal_zero_discrepancy`.
- Proposition 2, Equations (5)–(8) (`main.tex:306-353`):
  `Monotone.isMonoIncAt_xorShift_false`, `Monotone.isMonoDecAt_xorShift_true`,
  `Monotone.isUnate_xorShift`, `xorShift_inj_on_iff`, `ndMonotoneXorEquiv`,
  `ndBalancedMonotoneXorEquiv`, `ndCountU_eq`, `ndCountBU_eq`, `countU_le`, `countBU_le`.
- Subsection 3.2, Tables 2–3 (`main.tex:538-589`): `countU_eq_reduction`, `countU_eq_sum_countM`,
  `ndCountU_eq_sum_countM`, `countBU_eq_reduction`, `countBU_eq_sum_countBM`,
  `ndCountBU_eq_sum_countBM`, `unate_small_counts`.

## Formalization notes

- `main.tex:291, 296` (Equation (4)): $\mathsf{B}_n = \binom{2^n}{2^{n-1}}$ is written for
  $n \ge 0$ and summed from $i = 0$, whereas Remark 1 states $\mathsf{B}_0 = 0$.
  `ndCountB_eq` begins at $i = 1$; `eqn_all_bal_zero_discrepancy` exhibits the $n = 0, 1$
  discrepancies.
- `main.tex:275-284` (Proposition 1): states Equations (2)–(3) without explicitly formulating
  dummy-variable invariance (`IsDummyInvariant`), shown necessary by
  `prop_nd_requires_dummy_invariance`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_14069

open BooleanFunction

/-! ### Proposition 1: Pivotal-Coordinate Decomposition and Binomial Inversion -/

/-- Extends an $i$-variable Boolean input $u : \mathrm{Fin}\,i \to \mathrm{Bool}$ along a map
$\iota : \mathrm{Fin}\,i \to \mathrm{Fin}\,n$ by assigning `false` outside the range of $\iota$. -/
noncomputable def extendWithFalse {i n : ℕ} (ι : Fin i → Fin n) (u : Fin i → Bool)
    (j : Fin n) : Bool :=
  if h : ∃ k : Fin i, ι k = j then u (Classical.choose h) else false

lemma extendWithFalse_def {i n : ℕ} (ι : Fin i → Fin n) (u : Fin i → Bool) :
    extendWithFalse ι u =
      fun j ↦ if h : ∃ k : Fin i, ι k = j then u (Classical.choose h) else false := by rfl

@[simp, grind =]
lemma extendWithFalse_comp {i n : ℕ} {ι : Fin i → Fin n} (hι : Function.Injective ι)
    (u : Fin i → Bool) : extendWithFalse ι u ∘ ι = u := by
  ext k; have hex : ∃ m : Fin i, ι m = ι k := ⟨k, rfl⟩
  simp only [Function.comp_apply, extendWithFalse, hex, ↓reduceDIte]
  rw [hι (Classical.choose_spec hex)]

lemma extendWithFalse_of_notMem {i n : ℕ} {ι : Fin i → Fin n} (u : Fin i → Bool) {j : Fin n}
    (hj : ¬ ∃ k : Fin i, ι k = j) : extendWithFalse ι u j = false := by
  simp [extendWithFalse, hj]

private lemma update_comp_orderEmb {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool)
    (k : Fin S.card) (b : Bool) :
    Function.update x (S.orderEmbOfFin rfl k) b ∘ S.orderEmbOfFin rfl =
      Function.update (x ∘ S.orderEmbOfFin rfl) k b := by
  ext m; by_cases hm : m = k <;> simp [hm]

/-- On a function $f$ whose pivotal coordinates lie in $S$, extending `x ∘ S.orderEmbOfFin rfl` by
`false` recovers the value of $f$ at $x$. -/
lemma eq_extendWithFalse_comp_of_pivotalCoords_subset {n : ℕ} {f : (Fin n → Bool) → Bool}
    {S : Finset (Fin n)} (hS : pivotalCoords f ⊆ S) (x : Fin n → Bool) :
    f (extendWithFalse (S.orderEmbOfFin rfl) (x ∘ S.orderEmbOfFin rfl)) = f x := by
  refine eq_of_eqOn_pivotalCoords fun j hj ↦ ?_
  have hrange : j ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hS hj
  obtain ⟨k, rfl⟩ := hrange
  change (extendWithFalse (S.orderEmbOfFin rfl) (x ∘ S.orderEmbOfFin rfl) ∘
    S.orderEmbOfFin rfl) k = x (S.orderEmbOfFin rfl k)
  rw [extendWithFalse_comp (S.orderEmbOfFin rfl).injective]; rfl

/-- Restricting $f$ to its pivotal coordinate set $S = \mathrm{piv}(f)$ via `extendWithFalse`
produces a non-degenerate Boolean function on `Fin S.card`. -/
theorem isNonDegenerate_restrictToPivotal {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsNonDegenerate (fun u : Fin (pivotalCoords f).card → Bool ↦
      f (extendWithFalse ((pivotalCoords f).orderEmbOfFin rfl) u)) := by
  let S := pivotalCoords f; let ι := S.orderEmbOfFin rfl
  rw [isNonDegenerate_def]; intro k
  rw [isNonDegenerateAt_iff_mem_pivotalCoords, mem_pivotalCoords_iff]
  obtain ⟨x, hx⟩ := mem_pivotalCoords_iff.mp (Finset.orderEmbOfFin_mem S rfl k)
  refine ⟨x ∘ ι, ?_⟩
  have hagree : ∀ b : Bool,
      f (extendWithFalse ι (Function.update (x ∘ ι) k b)) =
        f (Function.update x (ι k) b) := fun b ↦ by
    refine eq_of_eqOn_pivotalCoords fun j hj ↦ ?_
    have hj_range : j ∈ Set.range ι := by
      change j ∈ Set.range (S.orderEmbOfFin rfl); rw [Finset.range_orderEmbOfFin]; exact hj
    obtain ⟨m, rfl⟩ := hj_range
    change (extendWithFalse ι (Function.update (x ∘ ι) k b) ∘ ι) m =
      Function.update x (ι k) b (ι m)
    rw [extendWithFalse_comp ι.injective]; by_cases hm : m = k <;> simp [hm]
  change f (extendWithFalse ι (Function.update (x ∘ ι) k true)) ≠
    f (extendWithFalse ι (Function.update (x ∘ ι) k false))
  rw [hagree true, hagree false]; exact hx

/-- Lifting a non-degenerate function $g$ on `Fin S.card` along `S.orderEmbOfFin rfl` yields a
function whose pivotal coordinate set is exactly $S$. -/
theorem pivotalCoords_comp_orderEmbOfFin {n : ℕ} {S : Finset (Fin n)}
    {g : (Fin S.card → Bool) → Bool} (hg : IsNonDegenerate g) :
    pivotalCoords (fun x : Fin n → Bool ↦ g (x ∘ S.orderEmbOfFin rfl)) = S := by
  let ι := S.orderEmbOfFin rfl; ext j; rw [mem_pivotalCoords_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hj ↦ ?_⟩
  · by_contra hjS
    have hnot : ¬ ∃ k, ι k = j := fun ⟨k, hk⟩ ↦ hjS (hk ▸ Finset.orderEmbOfFin_mem S rfl k)
    apply hx; congr 1; ext k; have hne : S.orderEmbOfFin rfl k ≠ j := fun h ↦ hnot ⟨k, h⟩
    simp only [Function.comp_apply, Function.update_of_ne hne]
  · have hrange : j ∈ Set.range ι := by
      change j ∈ Set.range (S.orderEmbOfFin rfl); rwa [Finset.range_orderEmbOfFin]
    obtain ⟨k, rfl⟩ := hrange; rw [isNonDegenerate_def] at hg
    obtain ⟨u, hu⟩ := mem_pivotalCoords_iff.mp (isNonDegenerateAt_iff_mem_pivotalCoords.mp (hg k))
    refine ⟨extendWithFalse ι u, ?_⟩
    simpa [ι, update_comp_orderEmb, extendWithFalse_comp ι.injective] using hu

private lemma sigma_nd_prop_mk_eq_of_comp {P : BoolProperty} {n : ℕ}
    {S₁ S₂ : Finset (Fin n)} (hS : S₁ = S₂)
    (g₂ : {g : (Fin S₂.card → Bool) → Bool // IsNonDegenerate g ∧ g ∈ P S₂.card})
    (h₁ : IsNonDegenerate (fun u : Fin S₁.card → Bool ↦
      g₂.1 (extendWithFalse (S₁.orderEmbOfFin rfl) u ∘ S₂.orderEmbOfFin rfl)) ∧
      (fun u : Fin S₁.card → Bool ↦
        g₂.1 (extendWithFalse (S₁.orderEmbOfFin rfl) u ∘ S₂.orderEmbOfFin rfl)) ∈ P S₁.card) :
    (⟨S₁, ⟨fun u ↦ g₂.1 (extendWithFalse (S₁.orderEmbOfFin rfl) u ∘ S₂.orderEmbOfFin rfl), h₁⟩⟩ :
      Σ S : Finset (Fin n), {g : (Fin S.card → Bool) → Bool // IsNonDegenerate g ∧ g ∈ P S.card}) =
      ⟨S₂, g₂⟩ := by
  subst hS; congr 1; refine Subtype.ext (funext fun u ↦ ?_)
  dsimp only; rw [extendWithFalse_comp (S₁.orderEmbOfFin rfl).injective]

/-- Canonical bijection between pairs $(S, g)$ of a subset $S \subseteq \mathrm{Fin}\,n$ and a
non-degenerate function $g \in \mathcal{P}_{|S|}$, and $n$-variable functions $f \in \mathcal{P}_n$,
when $\mathcal{P}$ is invariant under dummy variables. -/
noncomputable def propDecompositionEquiv {P : BoolProperty} (hP : IsDummyInvariant P) (n : ℕ) :
    (Σ S : Finset (Fin n),
      {g : (Fin S.card → Bool) → Bool // IsNonDegenerate g ∧ g ∈ P S.card}) ≃
      {f : (Fin n → Bool) → Bool // f ∈ P n} where
  toFun p := ⟨fun x ↦ p.2.1 (x ∘ p.1.orderEmbOfFin rfl), by
    rw [isDummyInvariant_def] at hP; exact (hP (p.1.orderEmbOfFin rfl) p.2.1).mpr p.2.2.2⟩
  invFun f :=
    let S := pivotalCoords f.1; let ι := S.orderEmbOfFin rfl
    let g : (Fin S.card → Bool) → Bool := fun u ↦ f.1 (extendWithFalse ι u)
    have hfeq : f.1 = fun x ↦ g (x ∘ ι) := funext fun x ↦
      (eq_extendWithFalse_comp_of_pivotalCoords_subset (Finset.Subset.refl _) x).symm
    have hgP : g ∈ P S.card := by rw [isDummyInvariant_def] at hP; exact (hP ι g).mp (hfeq ▸ f.2)
    ⟨S, ⟨g, isNonDegenerate_restrictToPivotal f.1, hgP⟩⟩
  left_inv := fun ⟨S, ⟨g, hg_nd, hg_P⟩⟩ ↦
    sigma_nd_prop_mk_eq_of_comp (pivotalCoords_comp_orderEmbOfFin hg_nd) ⟨g, hg_nd, hg_P⟩ _
  right_inv f := Subtype.ext (funext fun x ↦
    eq_extendWithFalse_comp_of_pivotalCoords_subset (Finset.Subset.refl _) x)

/-- For any dummy-invariant property $\mathcal{P}$, the count $\mathsf{P}_n$ is the binomial
transform of $\mathsf{nd}\text{-}\mathsf{P}_i$. -/
theorem propCount_eq_sum_binomial {P : BoolProperty} (hP : IsDummyInvariant P) (n : ℕ) :
    propCount P n = ∑ i ∈ Finset.range (n + 1), n.choose i * ndPropCount P i := by
  classical
  let s : Finset ℕ := Finset.range (n + 1)
  let eGroup :
      (Σ S : Finset (Fin n),
        {g : (Fin S.card → Bool) → Bool // IsNonDegenerate g ∧ g ∈ P S.card}) ≃
      Σ i : s, {S : Finset (Fin n) // S.card = i.1} ×
        {g : (Fin i.1 → Bool) → Bool // IsNonDegenerate g ∧ g ∈ P i.1} :=
    ⟨fun ⟨S, g⟩ ↦ ⟨⟨S.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa using Finset.card_le_univ S))⟩, ⟨S, rfl⟩, g⟩,
      fun ⟨_, ⟨S, hS⟩, g⟩ ↦ ⟨S, hS ▸ g⟩, fun ⟨_, _⟩ ↦ rfl,
      by rintro ⟨⟨i, hi⟩, ⟨S, hS⟩, g⟩; dsimp only at hS; obtain rfl : i = S.card := hS.symm; rfl⟩
  have eTotal := (propDecompositionEquiv hP n).symm.trans eGroup
  rw [propCount_def, Nat.card_congr eTotal, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine (Finset.sum_coe_sort s fun i ↦
    Fintype.card ({S : Finset (Fin n) // S.card = i} ×
      {g : (Fin i → Bool) → Bool // IsNonDegenerate g ∧ g ∈ P i})).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_prod]; congr 1
  · have ePow : {S : Finset (Fin n) // S.card = i} ≃
        Finset.powersetCard i (Finset.univ : Finset (Fin n)) :=
      ⟨fun ⟨S, hS⟩ ↦ ⟨S, Finset.mem_powersetCard_univ.mpr hS⟩,
        fun ⟨S, hS⟩ ↦ ⟨S, Finset.mem_powersetCard_univ.mp hS⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [Fintype.card_congr ePow, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]
  · rw [← Nat.card_eq_fintype_card, ← ndPropCount_def]

private lemma sum_choose_mul_choose_pow {n r : ℕ} (hrn : r ≤ n) (a b : ℤ) :
    ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℤ) * a ^ (i - r) * b ^ (n - i) * (i.choose r : ℤ) =
      (n.choose r : ℤ) * (a + b) ^ (n - r) := by
  rw [(by omega : n + 1 = r + (n - r + 1)), Finset.sum_range_add]
  have hlow : ∑ i ∈ Finset.range r,
      (n.choose i : ℤ) * a ^ (i - r) * b ^ (n - i) * (i.choose r : ℤ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero]
  rw [hlow, zero_add]
  have hrewrite :
      ∑ k ∈ Finset.range (n - r + 1),
          (n.choose (r + k) : ℤ) * a ^ (r + k - r) * b ^ (n - (r + k)) * ((r + k).choose r : ℤ) =
        (n.choose r : ℤ) * ∑ k ∈ Finset.range (n - r + 1),
          a ^ k * b ^ (n - r - k) * ((n - r).choose k : ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (n.choose (r + k) : ℤ) * ((r + k).choose r : ℤ) =
        (n.choose r : ℤ) * ((n - r).choose k : ℤ) := by
      exact_mod_cast (by
        simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right r k) (n := n))
    rw [Nat.add_sub_cancel_left, show n - (r + k) = n - r - k by omega,
      show (n.choose (r + k) : ℤ) * a ^ k * b ^ (n - r - k) * ((r + k).choose r : ℤ) =
        ((n.choose (r + k) : ℤ) * ((r + k).choose r : ℤ)) * a ^ k * b ^ (n - r - k) by ring,
      hmul]; ring
  rw [hrewrite, ← add_pow a b (n - r)]

/-- Finite binomial transform inversion on `ℤ`: if $a_n = \sum_{i=0}^n \binom{n}{i} b_i$ for all
$n$, then $b_n = \sum_{i=0}^n (-1)^{n-i} \binom{n}{i} a_i$. -/
theorem binomial_inversion_int (a b : ℕ → ℤ)
    (h : ∀ n : ℕ, a n = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * b i) (n : ℕ) :
    b n = ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * (n.choose i : ℤ) * a i := by
  have hi_eq : ∀ i ∈ Finset.range (n + 1),
      a i = ∑ r ∈ Finset.range (n + 1), (i.choose r : ℤ) * b r := fun i hi ↦ by
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [h i]; refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hri ↦ ?_
    have hir : i < r := by simp only [Finset.mem_range, not_lt] at hri; omega
    rw [Nat.choose_eq_zero_of_lt hir, Nat.cast_zero, zero_mul]
  symm; calc
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * (n.choose i : ℤ) * a i
        = ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * (n.choose i : ℤ) *
            ∑ r ∈ Finset.range (n + 1), (i.choose r : ℤ) * b r :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hi_eq i hi]
    _ = ∑ r ∈ Finset.range (n + 1), b r * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℤ) * (1 : ℤ) ^ (i - r) * (-1 : ℤ) ^ (n - i) * (i.choose r : ℤ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow]; ring
    _ = ∑ r ∈ Finset.range (n + 1), b r * (if r = n then 1 else 0) :=
      Finset.sum_congr rfl fun r hr ↦ by
        have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [sum_choose_mul_choose_pow hrn 1 (-1)]
        rcases eq_or_ne r n with rfl | hrne
        · simp
        · simp [hrne, zero_pow (by omega : n - r ≠ 0)]
    _ = b n := by simp [Finset.sum_ite_eq']

/-- Natural-number formulation of finite binomial transform inversion cast to `ℤ`. -/
theorem binomial_inversion_nat (a b : ℕ → ℕ)
    (h : ∀ n : ℕ, a n = ∑ i ∈ Finset.range (n + 1), n.choose i * b i) (n : ℕ) :
    (b n : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * (n.choose i : ℤ) * (a i : ℤ) := by
  refine binomial_inversion_int (fun k ↦ (a k : ℤ)) (fun k ↦ (b k : ℤ)) (fun k ↦ ?_) n
  simpa only [Nat.cast_sum, Nat.cast_mul] using congrArg (Nat.cast (R := ℤ)) (h k)

/-- For any dummy-invariant property $\mathcal{P}$, $\mathsf{nd}\text{-}\mathsf{P}_n$ is the
inverse binomial transform of $\mathsf{P}_i$. -/
theorem ndPropCount_eq_alternating_sum {P : BoolProperty} (hP : IsDummyInvariant P) (n : ℕ) :
    (ndPropCount P n : ℤ) = ∑ i ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - i) * (n.choose i : ℤ) * (propCount P i : ℤ) :=
  binomial_inversion_nat (propCount P) (ndPropCount P) (propCount_eq_sum_binomial hP) n

/-- Sharpness witness showing that without `IsDummyInvariant`, the binomial transform formula
fails (e.g. for $P_0 = \mathrm{Set.univ}$ and $P_n = \emptyset$ for $n \ge 1$). -/
theorem prop_nd_requires_dummy_invariance :
    ∃ P : BoolProperty, ¬ IsDummyInvariant P ∧ propCount P 1 = 0 ∧
      (∑ i ∈ Finset.range 2, (1 : ℕ).choose i * ndPropCount P i) = 2 := by
  let P : BoolProperty := fun n ↦ if n = 0 then Set.univ else ∅
  refine ⟨P, ?_, ?_, ?_⟩
  · intro hP; rw [isDummyInvariant_def] at hP
    have hmem : (fun x : Fin 1 → Bool ↦ (fun _ : Fin 0 → Bool ↦ false) (x ∘
        (Finset.empty : Finset (Fin 1)).orderEmbOfFin rfl)) ∈ P 1 :=
      (hP (Finset.empty.orderEmbOfFin rfl) (fun _ ↦ false)).mpr (Set.mem_univ _)
    simp [P] at hmem
  · rw [propCount_def]; exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨_, hf⟩ ↦ by simp [P] at hf⟩)
  · have h0 : ndPropCount P 0 = 2 := by
      have hequiv : {f : (Fin 0 → Bool) → Bool // IsNonDegenerate f ∧ f ∈ P 0} ≃
          ((Fin 0 → Bool) → Bool) := ⟨Subtype.val,
        fun f ↦ ⟨f, isNonDegenerate_zero f, by simp [P]⟩, fun ⟨_, _, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      rw [ndPropCount_def, Nat.card_congr hequiv, Nat.card_eq_fintype_card, card_boolFun_zero]
    have h1 : ndPropCount P 1 = 0 := by
      rw [ndPropCount_def]; exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨_, _, hf⟩ ↦ by simp [P] at hf⟩)
    simp [Finset.sum_range_succ, h0, h1]

/-! ### Equation (4): All and Balanced Boolean Functions -/

/-- Exact count $\mathsf{A}_n = 2^{2^n}$ of all $n$-variable Boolean functions. -/
theorem countA_eq (n : ℕ) : countA n = 2 ^ 2 ^ n := by
  have hequiv : {f : (Fin n → Bool) → Bool // f ∈ propAll n} ≃ ((Fin n → Bool) → Bool) :=
    ⟨Subtype.val, fun f ↦ ⟨f, mem_propAll_iff.mpr trivial⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [countA_def, propCount_def, Nat.card_congr hequiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, card_boolCube]

/-- Alternating binomial sum for $\mathsf{nd}\text{-}\mathsf{A}_n$. -/
theorem ndCountA_eq (n : ℕ) : (ndCountA n : ℤ) =
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * (n.choose i : ℤ) * (2 ^ 2 ^ i : ℤ) := by
  rw [ndCountA_def, ndPropCount_eq_alternating_sum isDummyInvariant_propAll n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← countA_def, countA_eq]; push_cast; rfl

/-- There are $0$ balanced $0$-variable Boolean functions. -/
theorem countB_zero : countB 0 = 0 := by
  rw [countB_def, propCount_def]
  exact Nat.card_eq_zero.mpr
    (Or.inl ⟨fun ⟨f, hf⟩ ↦ not_isBalanced_zero f (mem_propBalanced_iff.mp hf)⟩)

/-- For $n \ge 1$, the number of $n$-variable balanced Boolean functions is
$\binom{2^n}{2^{n-1}}$. -/
theorem countB_eq_choose {n : ℕ} (hn : 1 ≤ n) :
    countB n = (2 ^ n).choose (2 ^ (n - 1)) := by
  classical
  let eBal : {f : (Fin n → Bool) → Bool // f ∈ propBalanced n} ≃
      Finset.powersetCard (2 ^ (n - 1)) (Finset.univ : Finset (Fin n → Bool)) :=
    ⟨fun ⟨f, hf⟩ ↦ ⟨boolSupport f, Finset.mem_powersetCard_univ.mpr (by
        rw [← wt_def, ← isBalanced_iff_wt_eq hn]; exact mem_propBalanced_iff.mp hf)⟩,
      fun ⟨s, hs⟩ ↦ ⟨(boolSupportOrderIso (Fin n → Bool)).symm s, by
        rw [mem_propBalanced_iff, isBalanced_iff_wt_eq hn, wt_def,
          ← boolSupportOrderIso_apply, (boolSupportOrderIso (Fin n → Bool)).apply_symm_apply s]
        exact Finset.mem_powersetCard_univ.mp hs⟩,
      fun ⟨f, _⟩ ↦ Subtype.ext ((boolSupportOrderIso (Fin n → Bool)).symm_apply_apply f),
      fun ⟨s, _⟩ ↦ Subtype.ext ((boolSupportOrderIso (Fin n → Bool)).apply_symm_apply s)⟩
  rw [countB_def, propCount_def, Nat.card_congr eBal, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, card_boolCube]

/-- Alternating binomial sum starting at $i = 1$ (since $\mathsf{B}_0 = 0$) for
$\mathsf{nd}\text{-}\mathsf{B}_n$. -/
theorem ndCountB_eq (n : ℕ) :
    (ndCountB n : ℤ) = ∑ i ∈ Finset.Ico 1 (n + 1),
      (-1 : ℤ) ^ (n - i) * (n.choose i : ℤ) * (((2 ^ i).choose (2 ^ (i - 1))) : ℤ) := by
  rw [ndCountB_def, ndPropCount_eq_alternating_sum isDummyInvariant_propBalanced n,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n),
    ← countB_def, countB_zero, Nat.cast_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← countB_def, countB_eq_choose (Finset.mem_Ico.mp hi).1]

/-- Discrepancy witness at $n = 0$: $\mathsf{B}_0 = 0$, the exponent $0 - 1$ is negative in
$\mathbb{Z}$ (and $(2^0).\mathrm{choose}\,(2^{0-1}) = 1 \ne 0$ under natural-number subtraction),
and including any nonzero $i = 0$ term $c_0 \ne 0$ shifts $\mathsf{nd}\text{-}\mathsf{B}_1$. -/
theorem eqn_all_bal_zero_discrepancy :
    countB 0 = 0 ∧ (0 : ℤ) - 1 < 0 ∧
      countB 0 ≠ (2 ^ 0).choose (2 ^ (0 - 1)) ∧
      (∀ c0 : ℤ, c0 ≠ 0 →
        (ndCountB 1 : ℤ) ≠
          (-1 : ℤ) ^ (1 - 0) * ((1 : ℕ).choose 0 : ℤ) * c0 +
            (-1 : ℤ) ^ (1 - 1) * ((1 : ℕ).choose 1 : ℤ) *
              (((2 ^ 1).choose (2 ^ (1 - 1))) : ℤ)) ∧
      (ndCountB 1 : ℤ) ≠ ∑ i ∈ Finset.range 2,
        (-1 : ℤ) ^ (1 - i) * ((1 : ℕ).choose i : ℤ) * (((2 ^ i).choose (2 ^ (i - 1))) : ℤ) := by
  have h1 : (ndCountB 1 : ℤ) = 2 := by
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [ndCountB_eq, hIco, Finset.sum_singleton]; norm_num
  refine ⟨countB_zero, by omega, by rw [countB_zero]; decide, ?_, ?_⟩
  · intro c0 hc0
    rw [h1]
    norm_num
    omega
  · rw [h1]
    norm_num [Finset.sum_range_succ]

/-! ### Proposition 2: Input-XOR Bijection from Monotone to Unate Functions -/

/-- For a monotone function $f$, XOR-translating the input by $\bm{\alpha}$ preserves coordinatewise
increasing monotonicity wherever $\alpha_i = \mathrm{false}$. -/
lemma Monotone.isMonoIncAt_xorShift_false {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    (α : Fin n → Bool) {i : Fin n} (hα : α i = false) : IsMonoIncAt (xorShift α f) i := by
  rw [isMonoIncAt_iff]; intro x; simp only [xorShift_apply]
  refine hf fun j ↦ ?_; by_cases hj : j = i <;> simp [hj, hα]

/-- For a monotone function $f$, XOR-translating the input by $\bm{\alpha}$ gives coordinatewise
decreasing monotonicity wherever $\alpha_i = \mathrm{true}$. -/
lemma Monotone.isMonoDecAt_xorShift_true {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    (α : Fin n → Bool) {i : Fin n} (hα : α i = true) : IsMonoDecAt (xorShift α f) i := by
  rw [isMonoDecAt_iff]; intro x; simp only [xorShift_apply]
  refine hf fun j ↦ ?_; by_cases hj : j = i <;> simp [hj, hα]

/-- Every input-XOR shift $f_{\bm{\alpha}}$ of a monotone Boolean function $f$ is unate. -/
theorem Monotone.isUnate_xorShift {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    (α : Fin n → Bool) : IsUnate (xorShift α f) := by
  rw [isUnate_iff]; intro i; cases hα : α i
  · exact Or.inl (Monotone.isMonoIncAt_xorShift_false hf α hα)
  · exact Or.inr (Monotone.isMonoDecAt_xorShift_true hf α hα)

/-- For a monotone Boolean function $f$, the $2^n$ XOR-shifts $f_{\bm{\alpha}}$ are pairwise
distinct if and only if $f$ is non-degenerate. -/
theorem xorShift_inj_on_iff {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f) :
    Function.Injective (fun α ↦ xorShift α f) ↔ IsNonDegenerate f := by
  refine ⟨fun hinj ↦ ?_, fun hnd α β heq ↦ ?_⟩
  · rw [isNonDegenerate_def]; intro i; by_contra hdeg
    rw [isNonDegenerateAt_iff_mem_pivotalCoords, mem_pivotalCoords_iff] at hdeg; push Not at hdeg
    let α : Fin n → Bool := fun _ ↦ false
    let β : Fin n → Bool := fun j ↦ decide (j = i)
    have hαβ_eq : xorShift α f = xorShift β f := by
      ext x; simp only [xorShift_apply, α, β]
      have h1 : (fun j ↦ xor (x j) false) = x := by ext j; simp
      have h2 : (fun j ↦ xor (x j) (decide (j = i))) = flipCoord i x := by
        ext j; by_cases hj : j = i <;> simp [flipCoord_apply, hj]
      rw [h1, h2]; cases hxi : x i
      · have hx1 : x = Function.update x i false := by rw [← hxi, Function.update_eq_self]
        have hx2 : flipCoord i x = Function.update x i true := by simp [flipCoord_def, hxi]
        rw [congrArg f hx1, congrArg f hx2, hdeg x]
      · have hx1 : x = Function.update x i true := by rw [← hxi, Function.update_eq_self]
        have hx2 : flipCoord i x = Function.update x i false := by simp [flipCoord_def, hxi]
        rw [congrArg f hx1, congrArg f hx2, ← hdeg x]
    have hi := congr_fun (hinj hαβ_eq) i; simp [α, β] at hi
  · by_contra hne
    have hex : ∃ j : Fin n, α j ≠ β j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hclash : ∀ {γ δ : Fin n → Bool}, xorShift γ f = xorShift δ f →
        γ j = false → δ j = true → False := by
      intro γ δ hgd hγ hδ
      have hinc := Monotone.isMonoIncAt_xorShift_false hf γ hγ
      have hdec := Monotone.isMonoDecAt_xorShift_true hf δ hδ
      have hndγ : IsNonDegenerate (xorShift γ f) := (isNonDegenerate_xorShift_iff γ).mpr hnd
      rw [isNonDegenerate_def] at hndγ
      obtain ⟨z, hz⟩ := mem_pivotalCoords_iff.mp
        (isNonDegenerateAt_iff_mem_pivotalCoords.mp (hndγ j))
      have hle1 := isMonoIncAt_iff.mp hinc z
      have hle2 : (xorShift γ f) (Function.update z j true) ≤
          (xorShift γ f) (Function.update z j false) := by
        rw [hgd]; exact isMonoDecAt_iff.mp hdec z
      exact hz (le_antisymm hle2 hle1)
    cases hαj : α j <;> cases hβj : β j <;>
      first | exact hj (hαj.trans hβj.symm) | exact hclash heq hαj hβj |
        exact hclash heq.symm hβj hαj

private noncomputable def unatePolarity {n : ℕ} (f : (Fin n → Bool) → Bool) : Fin n → Bool :=
  fun i ↦ by classical exact decide (IsMonoDecAt f i)

private lemma monotone_xorShift_unatePolarity {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsUnate f) : Monotone (xorShift (unatePolarity f) f) := by
  classical
  rw [monotone_iff_forall_isMonoIncAt]; intro i; rw [isMonoIncAt_iff]; intro x
  simp only [xorShift_apply]
  let y : Fin n → Bool := fun j ↦ xor (x j) (unatePolarity f j)
  have hupd : ∀ b : Bool, (fun j ↦ xor (Function.update x i b j) (unatePolarity f j)) =
      Function.update y i (xor b (unatePolarity f i)) := fun b ↦ by
    ext j; by_cases hj : j = i <;> simp [y, hj]
  rw [hupd false, hupd true]; cases hp : unatePolarity f i
  · have hnot : ¬ IsMonoDecAt f i := by simpa [unatePolarity] using hp
    simpa [hp] using isMonoIncAt_iff.mp ((isUnate_iff.mp hf i).resolve_right hnot) y
  · have hdec : IsMonoDecAt f i := by simpa [unatePolarity] using hp
    simpa [hp] using isMonoDecAt_iff.mp hdec y

private lemma unatePolarity_xorShift_of_monotone {n : ℕ} (α : Fin n → Bool)
    {g : (Fin n → Bool) → Bool} (hg_nd : IsNonDegenerate g) (hg_mono : Monotone g) :
    unatePolarity (xorShift α g) = α := by
  classical
  ext i; simp only [unatePolarity]
  cases hα : α i
  · rw [decide_eq_false_iff_not]; intro hdec
    have hinc := Monotone.isMonoIncAt_xorShift_false hg_mono α hα
    have hnd' : IsNonDegenerate (xorShift α g) := (isNonDegenerate_xorShift_iff α).mpr hg_nd
    rw [isNonDegenerate_def] at hnd'
    exact isMonoIncAt_and_isMonoDecAt_iff_not_isNonDegenerateAt.mp ⟨hinc, hdec⟩ (hnd' i)
  · exact decide_eq_true (Monotone.isMonoDecAt_xorShift_true hg_mono α hα)

/-- Canonical bijection between pairs `(α, g)` of an input-XOR shift $\bm{\alpha} \in \{0, 1\}^n$
and a non-degenerate monotone function $g$, and non-degenerate unate functions $f$. -/
noncomputable def ndMonotoneXorEquiv (n : ℕ) :
    (Fin n → Bool) × {g : (Fin n → Bool) → Bool // IsNonDegenerate g ∧ Monotone g} ≃
      {f : (Fin n → Bool) → Bool // IsNonDegenerate f ∧ IsUnate f} where
  toFun p := ⟨xorShift p.1 p.2.1,
    (isNonDegenerate_xorShift_iff p.1).mpr p.2.2.1, Monotone.isUnate_xorShift p.2.2.2 p.1⟩
  invFun f := let α := unatePolarity f.1
    ⟨α, ⟨xorShift α f.1, (isNonDegenerate_xorShift_iff α).mpr f.2.1,
      monotone_xorShift_unatePolarity f.2.2⟩⟩
  left_inv := fun ⟨α, ⟨g, hg_nd, hg_mono⟩⟩ ↦ by
    have hpol := unatePolarity_xorShift_of_monotone α hg_nd hg_mono
    refine Prod.ext hpol (Subtype.ext ?_); dsimp; rw [hpol, xorShift_xorShift_self]
  right_inv f := Subtype.ext (xorShift_xorShift_self (unatePolarity f.1) f.1)

/-- Balanced specialization of `ndMonotoneXorEquiv`: input-XOR translation gives a bijection onto
non-degenerate balanced unate functions. -/
noncomputable def ndBalancedMonotoneXorEquiv (n : ℕ) :
    (Fin n → Bool) ×
        {g : (Fin n → Bool) → Bool // IsNonDegenerate g ∧ IsBalanced g ∧ Monotone g} ≃
      {f : (Fin n → Bool) → Bool // IsNonDegenerate f ∧ IsBalanced f ∧ IsUnate f} where
  toFun p := ⟨xorShift p.1 p.2.1,
    (isNonDegenerate_xorShift_iff p.1).mpr p.2.2.1,
    (isBalanced_xorShift_iff p.1).mpr p.2.2.2.1, Monotone.isUnate_xorShift p.2.2.2.2 p.1⟩
  invFun f := let α := unatePolarity f.1
    ⟨α, ⟨xorShift α f.1, (isNonDegenerate_xorShift_iff α).mpr f.2.1,
      (isBalanced_xorShift_iff α).mpr f.2.2.1, monotone_xorShift_unatePolarity f.2.2.2⟩⟩
  left_inv := fun ⟨α, ⟨g, hg_nd, _, hg_mono⟩⟩ ↦ by
    have hpol := unatePolarity_xorShift_of_monotone α hg_nd hg_mono
    refine Prod.ext hpol (Subtype.ext ?_); dsimp; rw [hpol, xorShift_xorShift_self]
  right_inv f := Subtype.ext (xorShift_xorShift_self (unatePolarity f.1) f.1)

/-- $\mathsf{nd}\text{-}\mathsf{U}_n = 2^n \cdot \mathsf{nd}\text{-}\mathsf{M}_n$. -/
theorem ndCountU_eq (n : ℕ) : ndCountU n = 2 ^ n * ndCountM n := by
  classical
  have eM : {g : (Fin n → Bool) → Bool // IsNonDegenerate g ∧ g ∈ propMonotone n} ≃
      {g : (Fin n → Bool) → Bool // IsNonDegenerate g ∧ Monotone g} :=
    Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦ mem_propMonotone_iff
  have eU : {f : (Fin n → Bool) → Bool // IsNonDegenerate f ∧ f ∈ propUnate n} ≃
      {f : (Fin n → Bool) → Bool // IsNonDegenerate f ∧ IsUnate f} :=
    Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦ mem_propUnate_iff
  have eFinal :=
    ((Equiv.prodCongr (Equiv.refl (Fin n → Bool)) eM).trans (ndMonotoneXorEquiv n)).trans eU.symm
  rw [ndCountU_def, ndPropCount_def, ← Nat.card_congr eFinal, ndCountM_def, ndPropCount_def,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod, card_boolCube]

/-- $\mathsf{nd}\text{-}\mathsf{BU}_n = 2^n \cdot \mathsf{nd}\text{-}\mathsf{BM}_n$. -/
theorem ndCountBU_eq (n : ℕ) : ndCountBU n = 2 ^ n * ndCountBM n := by
  classical
  have eM : {g : (Fin n → Bool) → Bool // IsNonDegenerate g ∧ g ∈ propBalancedMonotone n} ≃
      {g : (Fin n → Bool) → Bool // IsNonDegenerate g ∧ IsBalanced g ∧ Monotone g} :=
    Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦ mem_propBalancedMonotone_iff
  have eU : {f : (Fin n → Bool) → Bool // IsNonDegenerate f ∧ f ∈ propBalancedUnate n} ≃
      {f : (Fin n → Bool) → Bool // IsNonDegenerate f ∧ IsBalanced f ∧ IsUnate f} :=
    Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦ mem_propBalancedUnate_iff
  have eFinal :=
    ((Equiv.prodCongr (Equiv.refl (Fin n → Bool)) eM).trans
      (ndBalancedMonotoneXorEquiv n)).trans eU.symm
  rw [ndCountBU_def, ndPropCount_def, ← Nat.card_congr eFinal, ndCountBM_def, ndPropCount_def,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod, card_boolCube]

private lemma propCount_le_two_pow_mul {P Q : BoolProperty} (hP : IsDummyInvariant P)
    (hQ : IsDummyInvariant Q) (hnd : ∀ i : ℕ, ndPropCount P i = 2 ^ i * ndPropCount Q i)
    (n : ℕ) : propCount P n ≤ 2 ^ n * propCount Q n := by
  rw [propCount_eq_sum_binomial hP n, propCount_eq_sum_binomial hQ n, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hnd i, show n.choose i * (2 ^ i * ndPropCount Q i) = 2 ^ i * (n.choose i * ndPropCount Q i)
    by ring]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hin)

/-- Upper bound $\mathsf{U}_n \le 2^n \cdot \mathsf{M}_n$. -/
theorem countU_le (n : ℕ) : countU n ≤ 2 ^ n * countM n := by
  rw [countU_def, countM_def]
  exact propCount_le_two_pow_mul isDummyInvariant_propUnate isDummyInvariant_propMonotone
    (fun i ↦ by rw [← ndCountU_def, ← ndCountM_def, ndCountU_eq i]) n

/-- Upper bound $\mathsf{BU}_n \le 2^n \cdot \mathsf{BM}_n$. -/
theorem countBU_le (n : ℕ) : countBU n ≤ 2 ^ n * countBM n := by
  rw [countBU_def, countBM_def]
  exact propCount_le_two_pow_mul isDummyInvariant_propBalancedUnate
    isDummyInvariant_propBalancedMonotone
    (fun i ↦ by rw [← ndCountBU_def, ← ndCountBM_def, ndCountBU_eq i]) n

/-! ### Subsection 3.2: Count Reductions and Small-$n$ Verifications -/

private lemma double_sum_binomial_scale_two {n : ℕ} (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (2 : ℤ) ^ i *
        ∑ j ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * f j =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (2 : ℤ) ^ j * f j := by
  have hi_eq : ∀ i ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * f j) =
        ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * f j := fun i hi ↦ by
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hji ↦ ?_
    have hij : i < j := by simp only [Finset.mem_range, not_lt] at hji; omega
    rw [Nat.choose_eq_zero_of_lt hij, Nat.cast_zero, mul_zero, zero_mul]
  calc
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (2 : ℤ) ^ i *
        ∑ j ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * f j
        = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (2 : ℤ) ^ i *
            ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * f j :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hi_eq i hi]
    _ = ∑ j ∈ Finset.range (n + 1), f j * ((2 : ℤ) ^ j * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℤ) * (-2 : ℤ) ^ (i - j) * (1 : ℤ) ^ (n - i) * (i.choose j : ℤ)) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hji : j ≤ i
      · have hpow : (2 : ℤ) ^ i * (-1 : ℤ) ^ (i - j) = (2 : ℤ) ^ j * (-2 : ℤ) ^ (i - j) := by
          rw [show i = j + (i - j) by omega, pow_add, Nat.add_sub_cancel_left, mul_assoc,
            ← mul_pow, show (2 : ℤ) * (-1 : ℤ) = -2 by norm_num]
        rw [one_pow, mul_one, show (n.choose i : ℤ) * (2 : ℤ) ^ i *
          ((-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * f j) =
          f j * ((2 : ℤ) ^ i * (-1 : ℤ) ^ (i - j)) * (n.choose i : ℤ) * (i.choose j : ℤ) by ring,
          hpow]; ring
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp hji)]; simp
    _ = ∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (2 : ℤ) ^ j * f j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [sum_choose_mul_choose_pow (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (-2) 1,
        show (-2 : ℤ) + 1 = -1 by norm_num]; ring

private lemma propCount_reduction_of_nd_eq_two_pow {P Q : BoolProperty} (hP : IsDummyInvariant P)
    (hQ : IsDummyInvariant Q) (hnd : ∀ i : ℕ, ndPropCount P i = 2 ^ i * ndPropCount Q i)
    (n : ℕ) :
    (propCount P n : ℤ) = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (2 : ℤ) ^ i *
      ∑ j ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * (propCount Q j : ℤ) := by
  have h1 := congrArg (Nat.cast (R := ℤ)) (propCount_eq_sum_binomial hP n)
  push_cast at h1; rw [h1]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hnd i, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ndPropCount_eq_alternating_sum hQ i]; ring

/-- Reduction expressing $\mathsf{U}_n$ via binomial transform inversion from
$\{\mathsf{M}_j\}_{j \le n}$. -/
theorem countU_eq_reduction (n : ℕ) :
    (countU n : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (2 : ℤ) ^ i *
        ∑ j ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * (countM j : ℤ) := by
  rw [countU_def]; simp_rw [countM_def]
  exact propCount_reduction_of_nd_eq_two_pow isDummyInvariant_propUnate
    isDummyInvariant_propMonotone (fun i ↦ by rw [← ndCountU_def, ← ndCountM_def, ndCountU_eq i]) n

/-- Simplified single-sum reduction for $\mathsf{U}_n$ in terms of $\{\mathsf{M}_j\}_{j \le n}$:
$\mathsf{U}_n = \sum_{j=0}^n (-1)^{n-j} \binom{n}{j} 2^j \mathsf{M}_j$. -/
theorem countU_eq_sum_countM (n : ℕ) :
    (countU n : ℤ) = ∑ j ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (2 : ℤ) ^ j * (countM j : ℤ) :=
  (countU_eq_reduction n).trans (double_sum_binomial_scale_two _)

/-- Alternating binomial sum for $\mathsf{nd}\text{-}\mathsf{U}_n$ in terms of
$\{\mathsf{M}_j\}_{j \le n}$. -/
theorem ndCountU_eq_sum_countM (n : ℕ) :
    (ndCountU n : ℤ) = (2 : ℤ) ^ n *
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (countM j : ℤ) := by
  rw [ndCountU_eq n, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ndCountM_def,
    ndPropCount_eq_alternating_sum isDummyInvariant_propMonotone n]; simp_rw [countM_def]

/-- Reduction expressing $\mathsf{BU}_n$ via binomial transform inversion from
$\{\mathsf{BM}_j\}_{j \le n}$. -/
theorem countBU_eq_reduction (n : ℕ) :
    (countBU n : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (2 : ℤ) ^ i *
        ∑ j ∈ Finset.range (i + 1),
          (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * (countBM j : ℤ) := by
  rw [countBU_def]; simp_rw [countBM_def]
  exact propCount_reduction_of_nd_eq_two_pow isDummyInvariant_propBalancedUnate
    isDummyInvariant_propBalancedMonotone
    (fun i ↦ by rw [← ndCountBU_def, ← ndCountBM_def, ndCountBU_eq i]) n

/-- Simplified single-sum reduction for $\mathsf{BU}_n$ in terms of $\{\mathsf{BM}_j\}_{j \le n}$:
$\mathsf{BU}_n = \sum_{j=0}^n (-1)^{n-j} \binom{n}{j} 2^j \mathsf{BM}_j$. -/
theorem countBU_eq_sum_countBM (n : ℕ) :
    (countBU n : ℤ) = ∑ j ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (2 : ℤ) ^ j * (countBM j : ℤ) :=
  (countBU_eq_reduction n).trans (double_sum_binomial_scale_two _)

/-- Alternating binomial sum for $\mathsf{nd}\text{-}\mathsf{BU}_n$ in terms of
$\{\mathsf{BM}_j\}_{j \le n}$. -/
theorem ndCountBU_eq_sum_countBM (n : ℕ) :
    (ndCountBU n : ℤ) = (2 : ℤ) ^ n *
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (countBM j : ℤ) := by
  rw [ndCountBU_eq n, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ndCountBM_def,
    ndPropCount_eq_alternating_sum isDummyInvariant_propBalancedMonotone n]; simp_rw [countBM_def]

/-! #### Small-$n$ Count Verifications ($n = 0, 1, 2$, Tables 2 and 3) -/

private lemma isNonDegenerate_fin1_coord0 : IsNonDegenerate (fun x : Fin 1 → Bool ↦ x 0) := by
  rw [isNonDegenerate_def]; intro i; fin_cases i
  exact isNonDegenerateAt_iff_mem_pivotalCoords.mpr
    (mem_pivotalCoords_iff.mpr ⟨fun _ ↦ false, by decide⟩)

private lemma nd_mono_one_eq_id {f : (Fin 1 → Bool) → Bool} (hnd : IsNonDegenerate f)
    (hm : Monotone f) : f = fun x : Fin 1 → Bool ↦ x 0 := by
  rw [isNonDegenerate_def] at hnd
  obtain ⟨ht, hf⟩ := (Monotone.pivotalCoords_nonempty_iff hm).mp
    ⟨0, isNonDegenerateAt_iff_mem_pivotalCoords.mp (hnd 0)⟩
  ext x; cases hx0 : x 0
  · rw [show x = fun _ : Fin 1 ↦ false from funext fun i ↦ by fin_cases i; exact hx0, hf]
  · rw [show x = fun _ : Fin 1 ↦ true from funext fun i ↦ by fin_cases i; exact hx0, ht]

private lemma ndCountM_one : ndCountM 1 = 1 := by
  have huniq : Unique {f : (Fin 1 → Bool) → Bool // IsNonDegenerate f ∧ f ∈ propMonotone 1} :=
    ⟨⟨fun x ↦ x 0, isNonDegenerate_fin1_coord0, mem_propMonotone_iff.mpr (monotone_eval_coord 0)⟩,
      fun ⟨f, hnd, hm⟩ ↦ Subtype.ext (nd_mono_one_eq_id hnd (mem_propMonotone_iff.mp hm))⟩
  rw [ndCountM_def, ndPropCount_def, Nat.card_eq_fintype_card, Fintype.card_unique]

private def fin2Pair (a b : Bool) : Fin 2 → Bool := fun i ↦ if i = 0 then a else b

private lemma fin2_nd_mono_eq_and_or {f : (Fin 2 → Bool) → Bool} (hnd : IsNonDegenerate f)
    (hm : Monotone f) :
    f = (fun x : Fin 2 → Bool ↦ x 0 && x 1) ∨ f = (fun x : Fin 2 → Bool ↦ x 0 || x 1) := by
  rw [isNonDegenerate_def] at hnd
  obtain ⟨ht, hf⟩ := (Monotone.pivotalCoords_nonempty_iff hm).mp
    ⟨0, isNonDegenerateAt_iff_mem_pivotalCoords.mp (hnd 0)⟩
  have hf00 : f (fin2Pair false false) = false := by
    rwa [show fin2Pair false false = fun _ ↦ false by ext i; fin_cases i <;> rfl]
  have hf11 : f (fin2Pair true true) = true := by
    rwa [show fin2Pair true true = fun _ ↦ true by ext i; fin_cases i <;> rfl]
  have hmid : f (fin2Pair true false) = f (fin2Pair false true) := by
    by_contra hne; cases h10 : f (fin2Pair true false) <;> cases h01 : f (fin2Pair false true)
    · exact hne (h10.trans h01.symm)
    · refine absurd (hnd 0) ?_
      rw [isNonDegenerateAt_iff_mem_pivotalCoords, mem_pivotalCoords_iff]; push Not; intro x
      have hupd : ∀ b : Bool, f (Function.update x 0 b) = x 1 := fun b ↦ by
        rw [show Function.update x 0 b = fin2Pair b (x 1) by ext i; fin_cases i <;> simp [fin2Pair]]
        cases b <;> cases hx1 : x 1 <;> simp [hf00, h01, h10, hf11]
      rw [hupd true, hupd false]
    · refine absurd (hnd 1) ?_
      rw [isNonDegenerateAt_iff_mem_pivotalCoords, mem_pivotalCoords_iff]; push Not; intro x
      have hupd : ∀ b : Bool, f (Function.update x 1 b) = x 0 := fun b ↦ by
        rw [show Function.update x 1 b = fin2Pair (x 0) b by ext i; fin_cases i <;> simp [fin2Pair]]
        cases hx0 : x 0 <;> cases b <;> simp [hf00, h01, h10, hf11]
      rw [hupd true, hupd false]
    · exact hne (h10.trans h01.symm)
  have hself : ∀ x : Fin 2 → Bool, fin2Pair (x 0) (x 1) = x := fun x ↦ by
    ext i; fin_cases i <;> rfl
  cases hmval : f (fin2Pair true false)
  · left; ext x; rw [← hself x]; cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [fin2Pair, hf00, hf11, hmval, hmid.symm.trans hmval]
  · right; ext x; rw [← hself x]; cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [fin2Pair, hf00, hf11, hmval, hmid.symm.trans hmval]

private lemma fin2_nd_mono_and_or :
    ∀ {b : Bool}, (if b then IsNonDegenerate (fun x : Fin 2 → Bool ↦ x 0 || x 1) ∧
      Monotone (fun x : Fin 2 → Bool ↦ x 0 || x 1)
    else IsNonDegenerate (fun x : Fin 2 → Bool ↦ x 0 && x 1) ∧
      Monotone (fun x : Fin 2 → Bool ↦ x 0 && x 1))
  | false => ⟨by
      rw [isNonDegenerate_def]; intro i; fin_cases i <;>
        exact isNonDegenerateAt_iff_mem_pivotalCoords.mpr
          (mem_pivotalCoords_iff.mpr ⟨fun _ ↦ true, by decide⟩),
      fun x y hxy ↦ by
        have h0 := hxy 0; have h1 := hxy 1
        cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp_all⟩
  | true => ⟨by
      rw [isNonDegenerate_def]; intro i; fin_cases i <;>
        exact isNonDegenerateAt_iff_mem_pivotalCoords.mpr
          (mem_pivotalCoords_iff.mpr ⟨fun _ ↦ false, by decide⟩),
      fun x y hxy ↦ by
        have h0 := hxy 0; have h1 := hxy 1
        cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp_all⟩

private lemma ndCountM_two : ndCountM 2 = 2 := by
  have hequiv : {f : (Fin 2 → Bool) → Bool // IsNonDegenerate f ∧ f ∈ propMonotone 2} ≃ Bool :=
    ⟨fun f ↦ f.1 (fin2Pair true false), fun b ↦ match b with
      | false => ⟨fun x ↦ x 0 && x 1, (fin2_nd_mono_and_or (b := false)).1,
          mem_propMonotone_iff.mpr (fin2_nd_mono_and_or (b := false)).2⟩
      | true => ⟨fun x ↦ x 0 || x 1, (fin2_nd_mono_and_or (b := true)).1,
          mem_propMonotone_iff.mpr (fin2_nd_mono_and_or (b := true)).2⟩,
      fun ⟨f, hnd, hm⟩ ↦ by
        rcases fin2_nd_mono_eq_and_or hnd (mem_propMonotone_iff.mp hm) with rfl | rfl <;>
          exact Subtype.ext (by simp [fin2Pair]),
      fun b ↦ by cases b <;> simp [fin2Pair]⟩
  rw [ndCountM_def, ndPropCount_def, Nat.card_congr hequiv, Nat.card_eq_fintype_card,
    Fintype.card_bool]

/-- Small-$n$ unate and balanced-unate counts for $n \in \{0, 1, 2\}$. -/
theorem unate_small_counts :
    countU 0 = 2 ∧ ndCountU 0 = 2 ∧ countU 1 = 4 ∧ ndCountU 1 = 2 ∧
    countU 2 = 14 ∧ ndCountU 2 = 8 ∧ countBU 0 = 0 ∧ ndCountBU 0 = 0 ∧
    countBU 1 = 2 ∧ ndCountBU 1 = 2 ∧ countBU 2 = 4 ∧ ndCountBU 2 = 0 := by
  have hndu1 : ndCountU 1 = 2 := by rw [ndCountU_eq 1, ndCountM_one]; norm_num
  have hndu2 : ndCountU 2 = 8 := by rw [ndCountU_eq 2, ndCountM_two]; norm_num
  have hndbu0 : ndCountBU 0 = 0 := by rw [ndCountBU_eq 0, ndCountBM_zero]; norm_num
  have hndbu1 : ndCountBU 1 = 2 := by rw [ndCountBU_eq 1, ndCountBM_one]; norm_num
  have hndbu2 : ndCountBU 2 = 0 := by rw [ndCountBU_eq 2, ndCountBM_two]; norm_num
  refine ⟨?_, ndCountU_zero, ?_, hndu1, ?_, hndu2, ?_, hndbu0, ?_, hndbu1, ?_, hndbu2⟩ <;>
    simp only [countU_def, countBU_def, propCount_eq_sum_binomial isDummyInvariant_propUnate,
      propCount_eq_sum_binomial isDummyInvariant_propBalancedUnate, Finset.sum_range_succ,
      ← ndCountU_def, ← ndCountBU_def, ndCountU_zero, hndu1, hndu2, hndbu0, hndbu1, hndbu2] <;>
    decide

end Papers.arxiv_2304_14069
