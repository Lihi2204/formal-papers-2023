module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K Vishnu Namboothiri, Vinod Sivadasan, "A
   reciprocity theorem for the Cohen-Ramanujan sums and its application to Cohen-Ramanujan
   expansions in the second variable", arXiv:2312.05938, https://arxiv.org/abs/2312.05938.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05938.Reciprocity

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Direct Cohen–Ramanujan Expansions and Repaired Converse Theorem

This module formalizes the recursive coefficient construction, direct expansion sufficient
condition, and repaired converse theorem from Section 3 of `arXiv:2312.05938`:

1. Unique recursive construction of `crDualCoeff` ($a(k)$) from $f$ via
   $f(r) = \sum_{d \mid r} d^s \mu(d) a(d^s)$ on squarefree $r$ (`main.tex:204-207`).
2. Sufficient condition (`main.tex:203-220`) passing from `a` to
   $b(k^s) = \sum_{n=1}^\infty \mu(n) a(n^s k^s)$ and yielding
   $\mu(k) f(k) = \sum_{n=1}^\infty b(n^s) c_k^{(s)}(n^s)$ for all squarefree $k$ with absolute
   convergence (`crExpansion_first_to_second_of_squarefree`) and sharp bound $k^s$ replacing the
   source proof's $k$ (`crExpansion_first_to_second_norm_bound`).
3. Repaired converse theorem (`main.tex:237-239`, `crExpansion_converse_repaired`) under the
   required double absolute summability hypothesis `HasDoubleAbsConv s b` (the literal theorem
   without `HasDoubleAbsConv s b` is refuted in `Papers.arxiv-2312.05938.ConverseCounterexample`).

## Main declarations

- `crDualCoeff`, `sum_divisors_crDualCoeff`, `crDualCoeff_unique`, `exists_unique_crDualCoeff`.
- `summable_norm_of_hasDoubleProductSummable`.
- `crExpansion_first_to_second_of_squarefree`, `not_crExpansion_first_to_second_norm_bound_literal`,
  `crExpansion_first_to_second_norm_bound`.
- `crExpansion_converse_repaired`.

## Source correspondence (`main.tex`)

- Theorem (`main.tex:203-220`): `crExpansion_first_to_second_of_squarefree`,
  `crExpansion_first_to_second_norm_bound`, `exists_unique_crDualCoeff`.
- Proof estimate (`main.tex:231`): `not_crExpansion_first_to_second_norm_bound_literal` (refuting
  the literal factor $k$), `crExpansion_first_to_second_norm_bound` (sharp factor $k^s$).
- Converse theorem (`main.tex:237-239`): `crExpansion_converse_repaired` (with disproof of the
  literal statement in `Papers.arxiv-2312.05938.ConverseCounterexample`).

## Formalization Notes

- In the proof at `main.tex:231`, the absolute convergence bound is written with factor $k$ instead
  of $k^s$; `not_crExpansion_first_to_second_norm_bound_literal` refutes the literal bound with $k$
  and `crExpansion_first_to_second_norm_bound` proves the sharp bound with $k^s$.
- The theorem at `main.tex:237-239` omits Hardy–Wright double absolute summability
  `HasDoubleAbsConv s b`; `crExpansion_converse_repaired` proves the repaired version.
-/

public section

namespace Papers.arxiv_2312_05938

open PaperLib
open scoped ArithmeticFunction.Moebius

/-! ### Recursive Coefficient Construction (`eq:fk-defn`) -/

section RecursiveCoefficients

/-- Coefficient sequence $a(k)$ determined recursively by
$f(r) = \sum_{d \mid r} d^s \mu(d) a(d^s)$ on squarefree $r \ge 1$ and vanishing when $k = 0$ or
$k \neq (\overline{k})^s$. -/
@[expose] noncomputable def crDualCoeff (s : ℕ) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k ≠ 0 ∧ k = core k ^ s then
    (μ (core k) : ℂ) / ((core k ^ s : ℕ) : ℂ) *
      ∑ d ∈ (core k).divisors, (μ (core k / d) : ℂ) * f d
  else 0

/-- Definitional expansion of `crDualCoeff`. -/
theorem crDualCoeff_def (s : ℕ) (f : ℕ → ℂ) (k : ℕ) :
    crDualCoeff s f k =
      if k ≠ 0 ∧ k = core k ^ s then
        (μ (core k) : ℂ) / ((core k ^ s : ℕ) : ℂ) *
          ∑ d ∈ (core k).divisors, (μ (core k / d) : ℂ) * f d
      else 0 :=
  rfl

/-- At $k = 0$, `crDualCoeff s f 0 = 0`. -/
@[simp]
theorem crDualCoeff_zero (s : ℕ) (f : ℕ → ℂ) : crDualCoeff s f 0 = 0 := by
  rw [crDualCoeff_def, ite_eq_right (fun h ↦ h.1 rfl)]

/-- For $k \ge 1$ with $k \neq (\overline{k})^s$, `crDualCoeff s f k = 0`. -/
theorem crDualCoeff_eq_zero_of_ne_core_pow {s : ℕ} (f : ℕ → ℂ) {k : ℕ}
    (hk : k ≠ core k ^ s) : crDualCoeff s f k = 0 := by
  rw [crDualCoeff_def, ite_eq_right (fun h ↦ hk h.2)]

/-- Evaluation of `crDualCoeff s f (r ^ s)` when $r$ is squarefree and $1 \le s$. -/
theorem crDualCoeff_pow_of_squarefree {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℂ) {r : ℕ}
    (hr : Squarefree r) :
    crDualCoeff s f (r ^ s) =
      (μ r : ℂ) / ((r ^ s : ℕ) : ℂ) * ∑ d ∈ r.divisors, (μ (r / d) : ℂ) * f d := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hrs0 : r ^ s ≠ 0 := pow_ne_zero s hr0
  have hcore : core (r ^ s) = r := by
    rw [core_pow r hs, core_eq_self_of_squarefree hr]
  rw [crDualCoeff_def, ite_eq_left ⟨hrs0, by rw [hcore]⟩, hcore]

private lemma moebius_cast_sq_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (μ d : ℂ) * (μ d : ℂ) = 1 := by
  have h : μ d * μ d = 1 := by
    simpa only [sq] using ArithmeticFunction.moebius_sq_eq_one_of_squarefree hd
  exact_mod_cast h

/-- For $1 \le s$ and squarefree $r$, `crDualCoeff s f` satisfies the finite Möbius relation
`f r = ∑ d ∈ r.divisors, d ^ s * μ d * crDualCoeff s f (d ^ s)`. -/
theorem sum_divisors_crDualCoeff {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℂ) {r : ℕ}
    (hr : Squarefree r) :
    ∑ d ∈ r.divisors, ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * crDualCoeff s f (d ^ s) = f r := by
  have hsum : ∀ d ∈ r.divisors,
      ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * crDualCoeff s f (d ^ s) =
        ∑ e ∈ d.divisors, (μ (d / e) : ℂ) * f e := by
    intro d hd
    have hd_sq : Squarefree d := hr.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    have hds0 : ((d ^ s : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero s hd_sq.ne_zero)
    rw [crDualCoeff_pow_of_squarefree hs f hd_sq]
    calc
      ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) *
          ((μ d : ℂ) / ((d ^ s : ℕ) : ℂ) * ∑ e ∈ d.divisors, (μ (d / e) : ℂ) * f e)
        = (((d ^ s : ℕ) : ℂ) / ((d ^ s : ℕ) : ℂ)) * ((μ d : ℂ) * (μ d : ℂ)) *
            ∑ e ∈ d.divisors, (μ (d / e) : ℂ) * f e := by ring
      _ = ∑ e ∈ d.divisors, (μ (d / e) : ℂ) * f e := by
          rw [div_self hds0, moebius_cast_sq_of_squarefree hd_sq, one_mul, one_mul]
  rw [Finset.sum_congr rfl hsum]
  let g : ℕ → ℂ := fun n ↦ ∑ e ∈ n.divisors, (μ (n / e) : ℂ) * f e
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := g) (g := f)).mpr
    fun n hn ↦ by
      rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ (μ x : ℂ) * f y)]
  exact hinv r (Nat.pos_of_ne_zero hr.ne_zero)

/-- Any sequence `a : ℕ → ℂ` vanishing at $0$ and off $(\overline{k})^s$ that satisfies the
recursive relation on squarefree integers must coincide with `crDualCoeff s f`. -/
theorem crDualCoeff_unique {s : ℕ} (hs : 1 ≤ s) {f a : ℕ → ℂ} (ha0 : a 0 = 0)
    (ha_supp : ∀ k : ℕ, 1 ≤ k → k ≠ core k ^ s → a k = 0)
    (hf_rec : ∀ r : ℕ, Squarefree r →
      f r = ∑ d ∈ r.divisors, ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * a (d ^ s)) :
    ∀ k : ℕ, a k = crDualCoeff s f k := by
  intro k
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [ha0, crDualCoeff_zero]
  · by_cases hcore : k = core k ^ s
    · set r := core k
      have hr_sq : Squarefree r := squarefree_core k
      have hrs0 : ((r ^ s : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero s hr_sq.ne_zero)
      let g : ℕ → ℂ := fun d ↦ ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * a (d ^ s)
      let F : ℕ → ℂ := fun n ↦ ∑ d ∈ n.divisors, g d
      have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := g) (g := F)).mp
        (fun _ _ ↦ rfl) r (Nat.pos_of_ne_zero hr_sq.ne_zero)
      rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ (μ x : ℂ) * F y)] at hinv
      have hcongr : ∑ d ∈ r.divisors, (μ (r / d) : ℂ) * F d =
          ∑ d ∈ r.divisors, (μ (r / d) : ℂ) * f d := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_sq : Squarefree d := hr_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
        rw [hf_rec d hd_sq]
      rw [hcongr] at hinv
      have hpow : a (r ^ s) =
          (μ r : ℂ) / ((r ^ s : ℕ) : ℂ) * ∑ d ∈ r.divisors, (μ (r / d) : ℂ) * f d := by
        have hmul := congrArg (fun z : ℂ ↦ (μ r : ℂ) / ((r ^ s : ℕ) : ℂ) * z) hinv
        dsimp only [g] at hmul
        calc
          a (r ^ s) = ((r ^ s : ℕ) : ℂ) / ((r ^ s : ℕ) : ℂ) * ((μ r : ℂ) * (μ r : ℂ)) *
              a (r ^ s) := by
            rw [div_self hrs0, moebius_cast_sq_of_squarefree hr_sq, one_mul, one_mul]
          _ = (μ r : ℂ) / ((r ^ s : ℕ) : ℂ) * (((r ^ s : ℕ) : ℂ) * (μ r : ℂ) * a (r ^ s)) := by
            ring
          _ = (μ r : ℂ) / ((r ^ s : ℕ) : ℂ) * ∑ d ∈ r.divisors, (μ (r / d) : ℂ) * f d :=
            hmul.symm
      calc
        a k = a (r ^ s) := by rw [hcore]
        _ = crDualCoeff s f (r ^ s) := by rw [hpow, crDualCoeff_pow_of_squarefree hs f hr_sq]
        _ = crDualCoeff s f k := by rw [← hcore]
    · rw [ha_supp k (Nat.pos_of_ne_zero hk0) hcore, crDualCoeff_eq_zero_of_ne_core_pow f hcore]

/-- Existence and uniqueness of the recursive coefficient function $a(k)$ (`main.tex:204-207`). -/
theorem exists_unique_crDualCoeff {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℂ) :
    ∃! a : ℕ → ℂ, a 0 = 0 ∧ (∀ k : ℕ, 1 ≤ k → k ≠ core k ^ s → a k = 0) ∧
      ∀ r : ℕ, Squarefree r →
        f r = ∑ d ∈ r.divisors, ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * a (d ^ s) := by
  refine ⟨crDualCoeff s f, ⟨crDualCoeff_zero s f, fun _ _ ↦ crDualCoeff_eq_zero_of_ne_core_pow f,
    fun r hr ↦ (sum_divisors_crDualCoeff hs f hr).symm⟩, ?_⟩
  rintro a ⟨ha0, ha_supp, hf_rec⟩
  funext k
  exact crDualCoeff_unique hs ha0 ha_supp hf_rec k

end RecursiveCoefficients

/-! ### Shared Infinite-Sum Helpers -/

section Helpers

/-- Double product summability of $g$ implies absolute summability of $n \mapsto g(n + 1)$. -/
theorem summable_norm_of_hasDoubleProductSummable {g : ℕ → ℂ} (hg : HasDoubleProductSummable g) :
    Summable (fun n : ℕ ↦ ‖g (n + 1)‖) := by
  have hinj : Function.Injective (fun n : ℕ ↦ (n, 0)) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hcomp := (hasDoubleProductSummable_iff g |>.mp hg).comp_injective hinj
  refine hcomp.congr fun n ↦ ?_
  simp

/-- Reindex a `tsum` restricted to multiples of $d \ge 1$ as $\sum_{m=0}^\infty h((m+1)d)$. -/
theorem tsum_ite_dvd_eq {h : ℕ → ℂ} {d : ℕ} (hd : 1 ≤ d) :
    ∑' n : ℕ, (if d ∣ n + 1 then h (n + 1) else 0) = ∑' m : ℕ, h ((m + 1) * d) := by
  let φ : ℕ → ℕ := fun m ↦ (m + 1) * d - 1
  have hφ_inj : Function.Injective φ := by
    intro m₁ m₂ heq
    have h1 : 1 ≤ (m₁ + 1) * d := Nat.mul_pos (by omega) hd
    have h2 : 1 ≤ (m₂ + 1) * d := Nat.mul_pos (by omega) hd
    dsimp only [φ] at heq
    have hm : (m₁ + 1) * d = (m₂ + 1) * d := by omega
    exact Nat.succ_inj.mp (Nat.eq_of_mul_eq_mul_right hd hm)
  have hsupp : Function.support (fun n : ℕ ↦ if d ∣ n + 1 then h (n + 1) else 0) ⊆
      Set.range φ := by
    intro n hn
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn
    obtain ⟨m, hm⟩ := hn.1
    have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hm
      · exact Nat.pos_of_ne_zero hm0
    refine ⟨m - 1, ?_⟩
    dsimp only [φ]
    rw [Nat.sub_add_cancel hm1, mul_comm, ← hm]
    omega
  rw [← hφ_inj.tsum_eq hsupp]
  refine tsum_congr fun m ↦ ?_
  dsimp only [φ]
  have hge : 1 ≤ (m + 1) * d := Nat.mul_pos (by omega) hd
  rw [Nat.sub_add_cancel hge, ite_eq_left (dvd_mul_left d (m + 1))]

/-- Divisor sum identity $\sum_{d \mid k, d \mid n + 1} d^s \mu(d) = \mu(k) c_k^{(s)}((n+1)^s)$
for squarefree $k$ and $1 \le s$. -/
theorem sum_divisors_core_pow_eval {s k n : ℕ} (hs : 1 ≤ s) (hk : Squarefree k) :
    ∑ d ∈ k.divisors.filter (· ∣ n + 1), ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) =
      (μ k : ℂ) * Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ) := by
  rw [moebius_mul_cohenRamanujanSum_eq_sum_genGcd hs hk ((n + 1) ^ s),
    Nat.genGcd_pow_eq_pow_gcd hs k (n + 1)]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  have hgcd0 : k.gcd (n + 1) ≠ 0 := Nat.gcd_ne_zero_left hk.ne_zero
  have hpow0 : (k.gcd (n + 1)) ^ s ≠ 0 := pow_ne_zero s hgcd0
  refine ⟨fun ⟨⟨hdk, _⟩, hdn⟩ ↦ ?_, fun ⟨⟨_, _⟩, hdp⟩ ↦ ?_⟩
  · have hdg : d ∣ k.gcd (n + 1) := Nat.dvd_gcd hdk hdn
    have hpow : d ^ s ∣ (k.gcd (n + 1)) ^ s := pow_dvd_pow_of_dvd hdg s
    exact ⟨⟨(dvd_pow_self d (by omega)).trans hpow, hpow0⟩, hpow⟩
  · have hdg : d ∣ k.gcd (n + 1) := (Nat.pow_dvd_pow_iff (by omega)).mp hdp
    exact ⟨⟨hdg.trans (Nat.gcd_dvd_left k (n + 1)), hk.ne_zero⟩,
      hdg.trans (Nat.gcd_dvd_right k (n + 1))⟩

end Helpers

/-! ### Sufficient Condition and Repaired Converse (`main.tex:203-239`) -/

section SufficientAndConverse

/-- **Sufficient condition for a $CR'$-type expansion** (`main.tex:203-220`): under double absolute
summability `HasDoubleAbsConv s a`, setting $b(k^s) = \sum_{n=1}^\infty \mu(n) a(n^s k^s)$ (and
$0$ on non-$s$-th powers) gives $b(n) = 0$ for all $n \neq (\overline{n})^s$ and
$\mu(k) f(k) = \sum_{n=1}^\infty b(n^s) c_k^{(s)}(n^s)$ (converging absolutely) for every
squarefree $k$. -/
theorem crExpansion_first_to_second_of_squarefree {s : ℕ} (hs : 1 ≤ s) {f a b : ℕ → ℂ}
    (ha_supp : ∀ k : ℕ, 1 ≤ k → k ≠ core k ^ s → a k = 0)
    (hf_rec : ∀ k : ℕ, Squarefree k →
      f k = ∑ d ∈ k.divisors, ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * a (d ^ s))
    (ha_conv : HasDoubleAbsConv s a)
    (hb_defn : ∀ k : ℕ, 1 ≤ k →
      b (k ^ s) = ∑' n : ℕ, (μ (n + 1) : ℂ) * a ((n + 1) ^ s * k ^ s))
    (hb_nons : ∀ n : ℕ, 1 ≤ n → (¬ ∃ k : ℕ, n = k ^ s) → b n = 0) :
    (∀ n : ℕ, 1 ≤ n → n ≠ core n ^ s → b n = 0) ∧
      ∀ k : ℕ, Squarefree k →
        Summable (fun n : ℕ ↦
          ‖b ((n + 1) ^ s) * Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ)‖) ∧
          (μ k : ℂ) * f k =
            ∑' n : ℕ, b ((n + 1) ^ s) *
              Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ) := by
  have hg_conv : HasDoubleProductSummable (fun k ↦ a (k ^ s)) :=
    (hasDoubleAbsConv_iff s a).mp ha_conv
  have hb_defn' : ∀ k : ℕ, 1 ≤ k →
      b (k ^ s) = ∑' n : ℕ, (μ (n + 1) : ℂ) * a (((n + 1) * k) ^ s) := by
    intro k hk
    rw [hb_defn k hk]
    exact tsum_congr fun n ↦ by rw [mul_pow]
  have hb_supp : ∀ n : ℕ, 1 ≤ n → n ≠ core n ^ s → b n = 0 := by
    intro n hn hncore
    by_cases hpow : ∃ k : ℕ, n = k ^ s
    · obtain ⟨k, rfl⟩ := hpow
      have hk1 : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [zero_pow (by omega : s ≠ 0)] at hn
        · exact Nat.pos_of_ne_zero hk0
      have hnot_sq : ¬ Squarefree k := fun hsq ↦
        hncore ((pow_eq_core_pow_iff hs).mpr hsq)
      rw [hb_defn k hk1]
      have hzero : ∀ n : ℕ, (μ (n + 1) : ℂ) * a ((n + 1) ^ s * k ^ s) = 0 := fun n ↦ by
        have hnk_nsq : ¬ Squarefree ((n + 1) * k) := fun hsq ↦
          hnot_sq (hsq.squarefree_of_dvd (dvd_mul_left k (n + 1)))
        have hne : ((n + 1) * k) ^ s ≠ core (((n + 1) * k) ^ s) ^ s :=
          fun heq ↦ hnk_nsq ((pow_eq_core_pow_iff hs).mp heq)
        rw [← mul_pow, ha_supp _ (pow_pos (Nat.mul_pos (by omega) hk1) s) hne, mul_zero]
      simp_rw [hzero]
      exact tsum_zero
    · exact hb_nons n hn hpow
  refine ⟨hb_supp, fun k hk ↦ ?_⟩
  have hinv_one := hardy_wright_inversion_forward hg_conv hb_defn' (k := 1) le_rfl
  have hb_abs : Summable (fun n : ℕ ↦ ‖b ((n + 1) ^ s)‖) := by
    refine hinv_one.1.congr fun n ↦ by rw [mul_one]
  have hterm_abs : Summable (fun n : ℕ ↦
      ‖b ((n + 1) ^ s) * Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ)‖) := by
    refine (hb_abs.mul_left (k ^ s : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, mul_comm (k ^ s : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa only [Nat.cast_pow] using
      Complex.norm_cohenRamanujanSum_le s k (((n + 1) ^ s : ℕ) : ℤ)
  refine ⟨hterm_abs, ?_⟩
  have hf_eq : f k = ∑' n : ℕ, b ((n + 1) ^ s) *
      ∑ d ∈ k.divisors.filter (· ∣ n + 1), ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) := by
    have ha_step : ∀ d ∈ k.divisors, a (d ^ s) = ∑' m : ℕ, b (((m + 1) * d) ^ s) :=
      fun d hd ↦ (hardy_wright_inversion_forward hg_conv hb_defn'
        (Nat.pos_of_mem_divisors hd)).2
    have hsum_d : ∀ d ∈ k.divisors,
        ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * a (d ^ s) =
          ∑' n : ℕ, (if d ∣ n + 1 then ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * b ((n + 1) ^ s) else 0) :=
      fun d hd ↦ by
        rw [ha_step d hd, ← tsum_ite_dvd_eq (h := fun x ↦ b (x ^ s))
          (Nat.pos_of_mem_divisors hd), ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        split_ifs <;> simp
    have hsumm_d : ∀ d ∈ k.divisors, Summable (fun n : ℕ ↦
        if d ∣ n + 1 then ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * b ((n + 1) ^ s) else 0) := by
      intro d _
      refine Summable.of_norm ((hb_abs.mul_left ‖((d ^ s : ℕ) : ℂ) * (μ d : ℂ)‖).of_nonneg_of_le
        (fun n ↦ norm_nonneg (_ : ℂ)) fun n ↦ ?_)
      split_ifs
      · rw [norm_mul]
      · simp only [norm_zero]
        positivity
    calc
      f k = ∑ d ∈ k.divisors, ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * a (d ^ s) := hf_rec k hk
      _ = ∑ d ∈ k.divisors, ∑' n : ℕ,
            (if d ∣ n + 1 then ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * b ((n + 1) ^ s) else 0) :=
          Finset.sum_congr rfl hsum_d
      _ = ∑' n : ℕ, ∑ d ∈ k.divisors,
            (if d ∣ n + 1 then ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * b ((n + 1) ^ s) else 0) :=
          (Summable.tsum_finsetSum hsumm_d).symm
      _ = ∑' n : ℕ, b ((n + 1) ^ s) *
            ∑ d ∈ k.divisors.filter (· ∣ n + 1), ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) := by
          refine tsum_congr fun n ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
  have hcongr : ∑' n : ℕ, b ((n + 1) ^ s) *
      ((μ k : ℂ) * Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ)) =
      (μ k : ℂ) * ∑' n : ℕ, b ((n + 1) ^ s) *
        Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ by ring
  calc
    (μ k : ℂ) * f k
      = (μ k : ℂ) * ∑' n : ℕ, b ((n + 1) ^ s) *
          ∑ d ∈ k.divisors.filter (· ∣ n + 1), ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) := by
        rw [hf_eq]
    _ = (μ k : ℂ) * ∑' n : ℕ, b ((n + 1) ^ s) *
          ((μ k : ℂ) * Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ)) := by
        congr 1
        refine tsum_congr fun n ↦ ?_
        rw [sum_divisors_core_pow_eval hs hk]
    _ = (μ k : ℂ) * ((μ k : ℂ) * ∑' n : ℕ, b ((n + 1) ^ s) *
          Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ)) := by
        rw [hcongr]
    _ = ((μ k : ℂ) * (μ k : ℂ)) * ∑' n : ℕ, b ((n + 1) ^ s) *
          Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ) := by ring
    _ = ∑' n : ℕ, b ((n + 1) ^ s) *
          Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ) := by
        rw [moebius_cast_sq_of_squarefree hk, one_mul]

/-- **Disproof of the literal proof inequality at `main.tex:231`**: for $s = 2$ and $k = 3$, the
finite witness $a(9) = 1$ (and $a = 0$ elsewhere) satisfies all hypotheses of the direct expansion
theorem (`main.tex:203-220`), yet
$\sum_{n=1}^\infty \|b(n^2)\|\, \|c_3^{(2)}(n^2)\| = 9 > 6 = 3 \sum_{n,m \ge 1} \|a(n^2 m^2)\|$,
showing that the factor $k$ in `main.tex:231` must be replaced by $k^s$
(`crExpansion_first_to_second_norm_bound`). -/
theorem not_crExpansion_first_to_second_norm_bound_literal :
    ∃ (a b f : ℕ → ℂ),
      a 0 = 0 ∧
      (∀ m : ℕ, 1 ≤ m → m ≠ core m ^ 2 → a m = 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        f k = ∑ d ∈ k.divisors, ((d ^ 2 : ℕ) : ℂ) * (μ d : ℂ) * a (d ^ 2)) ∧
      HasDoubleAbsConv 2 a ∧
      (∀ m : ℕ, 1 ≤ m → b (m ^ 2) = ∑' n : ℕ, (μ (n + 1) : ℂ) * a ((n + 1) ^ 2 * m ^ 2)) ∧
      (∀ n : ℕ, 1 ≤ n → (¬ ∃ m : ℕ, n = m ^ 2) → b n = 0) ∧
      ¬ (∑' n : ℕ, ‖b ((n + 1) ^ 2) * Complex.cohenRamanujanSum 2 3 (((n + 1) ^ 2 : ℕ) : ℤ)‖ ≤
          (3 : ℝ) * ∑' p : ℕ × ℕ, ‖a ((p.1 + 1) ^ 2 * (p.2 + 1) ^ 2)‖) := by
  let a : ℕ → ℂ := fun n ↦ if n = 9 then 1 else 0
  let b : ℕ → ℂ := fun n ↦ if n = 1 then -1 else if n = 9 then 1 else 0
  let f : ℕ → ℂ := fun r ↦ ∑ d ∈ r.divisors, ((d ^ 2 : ℕ) : ℂ) * (μ d : ℂ) * a (d ^ 2)
  have hcore9 : core 9 = 3 := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide, core_prime_pow Nat.prime_three (by decide)]
  have hdouble_out : ∀ p : ℕ × ℕ, p ∉ Finset.range 3 ×ˢ Finset.range 3 →
      ‖a ((p.1 + 1) ^ 2 * (p.2 + 1) ^ 2)‖ = 0 := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hp
    have hgt : 16 ≤ (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2 := by
      rcases hp with h1 | h2
      · have : 16 ≤ (p.1 + 1) ^ 2 := by nlinarith
        exact this.trans (Nat.le_mul_of_pos_right _ (by positivity))
      · have : 16 ≤ (p.2 + 1) ^ 2 := by nlinarith
        exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
    simp [a, show (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2 ≠ 9 by omega]
  have hdouble_summ : Summable (fun p : ℕ × ℕ ↦ ‖a ((p.1 + 1) ^ 2 * (p.2 + 1) ^ 2)‖) :=
    summable_of_ne_finset_zero hdouble_out
  have hdouble_val :
      ∑' p : ℕ × ℕ, ‖a ((p.1 + 1) ^ 2 * (p.2 + 1) ^ 2)‖ = 2 := by
    rw [tsum_eq_sum hdouble_out, Finset.sum_product]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [a]
  have hsingle_out : ∀ n : ℕ, n ∉ Finset.range 3 →
      ‖b ((n + 1) ^ 2) * Complex.cohenRamanujanSum 2 3 (((n + 1) ^ 2 : ℕ) : ℤ)‖ = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hge : 16 ≤ (n + 1) ^ 2 := by nlinarith
    have hb0 : b ((n + 1) ^ 2) = 0 := by
      dsimp only [b]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hb0, zero_mul, norm_zero]
  have hc1 : Complex.cohenRamanujanSum 2 3 (1 : ℤ) = -1 := by
    rw [Complex.cohenRamanujanSum_prime Nat.prime_three (1 : ℤ)]
    have hndvd : ¬ (((3 ^ 2 : ℕ) : ℤ) ∣ (1 : ℤ)) := by decide
    rw [ite_eq_right hndvd]
  have hc9 : Complex.cohenRamanujanSum 2 3 (9 : ℤ) = 8 := by
    rw [Complex.cohenRamanujanSum_prime Nat.prime_three (9 : ℤ)]
    have hdvd : ((3 ^ 2 : ℕ) : ℤ) ∣ (9 : ℤ) := by decide
    rw [ite_eq_left hdvd]
    norm_num
  have hsingle_val :
      ∑' n : ℕ, ‖b ((n + 1) ^ 2) * Complex.cohenRamanujanSum 2 3 (((n + 1) ^ 2 : ℕ) : ℤ)‖ = 9 := by
    have h0 : ‖b ((0 + 1) ^ 2) * Complex.cohenRamanujanSum 2 3 (((0 + 1) ^ 2 : ℕ) : ℤ)‖ = 1 := by
      have hb1 : b ((0 + 1) ^ 2) = -1 := by dsimp only [b]; norm_num
      have hc1' : Complex.cohenRamanujanSum 2 3 (((0 + 1) ^ 2 : ℕ) : ℤ) = -1 := hc1
      rw [hb1, hc1']
      norm_num
    have h1 : ‖b ((1 + 1) ^ 2) * Complex.cohenRamanujanSum 2 3 (((1 + 1) ^ 2 : ℕ) : ℤ)‖ = 0 := by
      have hb4 : b ((1 + 1) ^ 2) = 0 := by dsimp only [b]; norm_num
      rw [hb4, zero_mul, norm_zero]
    have h2 : ‖b ((2 + 1) ^ 2) * Complex.cohenRamanujanSum 2 3 (((2 + 1) ^ 2 : ℕ) : ℤ)‖ = 8 := by
      have hb9 : b ((2 + 1) ^ 2) = 1 := by dsimp only [b]; norm_num
      have hc9' : Complex.cohenRamanujanSum 2 3 (((2 + 1) ^ 2 : ℕ) : ℤ) = 8 := hc9
      rw [hb9, hc9']
      norm_num
    rw [tsum_eq_sum hsingle_out, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h1, h2]
    norm_num
  refine ⟨a, b, f, by simp [a], fun m _ hm ↦ ?_, fun _ _ ↦ rfl, hdouble_summ, fun m hm ↦ ?_,
    fun n _ hno ↦ ?_, ?_⟩
  · by_cases hm9 : m = 9
    · exfalso; subst hm9; rw [hcore9] at hm; exact hm rfl
    · simp [a, hm9]
  · have hrow_out : ∀ n : ℕ, n ∉ Finset.range 3 →
        (μ (n + 1) : ℂ) * a ((n + 1) ^ 2 * m ^ 2) = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have hge : 16 ≤ (n + 1) ^ 2 * m ^ 2 := by
        have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
        have hn16 : 16 ≤ (n + 1) ^ 2 := by nlinarith
        exact hn16.trans (Nat.le_mul_of_pos_right _ hm1)
      simp [a, show (n + 1) ^ 2 * m ^ 2 ≠ 9 by omega]
    rw [tsum_eq_sum hrow_out, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rcases lt_or_ge m 4 with hm4 | hm4
    · interval_cases m
      · norm_num [a, b, ArithmeticFunction.moebius_apply_prime Nat.prime_three]
      · norm_num [a, b]
      · norm_num [a, b, ArithmeticFunction.moebius_apply_one]
    · have hm16 : 16 ≤ m ^ 2 := by nlinarith
      have h16_1 : 16 ≤ (0 + 1) ^ 2 * m ^ 2 := by nlinarith
      have h16_2 : 16 ≤ (1 + 1) ^ 2 * m ^ 2 := by nlinarith
      have h16_3 : 16 ≤ (2 + 1) ^ 2 * m ^ 2 := by nlinarith
      have hbm : b (m ^ 2) = 0 := by
        dsimp only [b]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have ha0 : a ((0 + 1) ^ 2 * m ^ 2) = 0 := by
        dsimp only [a]; exact ite_eq_right (by omega)
      have ha1 : a ((1 + 1) ^ 2 * m ^ 2) = 0 := by
        dsimp only [a]; exact ite_eq_right (by omega)
      have ha2 : a ((2 + 1) ^ 2 * m ^ 2) = 0 := by
        dsimp only [a]; exact ite_eq_right (by omega)
      rw [hbm, ha0, ha1, ha2, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
  · have hn1 : n ≠ 1 := fun h1 ↦ hno ⟨1, by rw [h1]; norm_num⟩
    have hn9 : n ≠ 9 := fun h9 ↦ hno ⟨3, by rw [h9]; norm_num⟩
    simp [b, hn1, hn9]
  · rw [hsingle_val, hdouble_val]
    norm_num

/-- Sharp absolute convergence estimate replacing the source proof's $k$ (`main.tex:231`) with
$k^s$: $\sum_{n=1}^\infty |b(n^s)| |c_k^{(s)}(n^s)| \le k^s \sum_{n=1}^\infty \sum_{m=1}^\infty
|a(n^s m^s)|$. -/
theorem crExpansion_first_to_second_norm_bound {s : ℕ} {a b : ℕ → ℂ}
    (ha_conv : HasDoubleAbsConv s a)
    (hb_defn : ∀ k : ℕ, 1 ≤ k →
      b (k ^ s) = ∑' n : ℕ, (μ (n + 1) : ℂ) * a ((n + 1) ^ s * k ^ s))
    (k : ℕ) :
    ∑' n : ℕ, ‖b ((n + 1) ^ s) * Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ)‖ ≤
      (k ^ s : ℝ) * ∑' p : ℕ × ℕ, ‖a ((p.1 + 1) ^ s * (p.2 + 1) ^ s)‖ := by
  have hg_conv : HasDoubleProductSummable (fun k ↦ a (k ^ s)) :=
    (hasDoubleAbsConv_iff s a).mp ha_conv
  have hb_defn' : ∀ m : ℕ, 1 ≤ m →
      b (m ^ s) = ∑' n : ℕ, (μ (n + 1) : ℂ) * a (((n + 1) * m) ^ s) := by
    intro m hm
    rw [hb_defn m hm]
    exact tsum_congr fun n ↦ by rw [mul_pow]
  have hinv := hardy_wright_inversion_forward hg_conv hb_defn' (k := 1) le_rfl
  have hb_abs : Summable (fun n : ℕ ↦ ‖b ((n + 1) ^ s)‖) := by
    refine hinv.1.congr fun n ↦ by rw [mul_one]
  have ha_abs : Summable (fun p : ℕ × ℕ ↦ ‖a ((p.1 + 1) ^ s * (p.2 + 1) ^ s)‖) := ha_conv
  have ha_swap : Summable (fun p : ℕ × ℕ ↦ ‖a ((p.2 + 1) ^ s * (p.1 + 1) ^ s)‖) := by
    have heq : (fun p : ℕ × ℕ ↦ ‖a ((p.2 + 1) ^ s * (p.1 + 1) ^ s)‖) =
        (fun p : ℕ × ℕ ↦ ‖a ((p.1 + 1) ^ s * (p.2 + 1) ^ s)‖) ∘ Prod.swap := by
      ext p; rfl
    rw [heq]
    exact ha_abs.comp_injective Prod.swap_injective
  have hb_le : ∀ m : ℕ, ‖b ((m + 1) ^ s)‖ ≤ ∑' n : ℕ, ‖a ((n + 1) ^ s * (m + 1) ^ s)‖ := by
    intro m
    rw [hb_defn (m + 1) (by omega)]
    have hrow_abs : Summable (fun n : ℕ ↦ ‖a ((n + 1) ^ s * (m + 1) ^ s)‖) := by
      have hinj : Function.Injective (fun n : ℕ ↦ (n, m)) := fun _ _ h ↦ (Prod.mk.inj h).1
      exact (ha_abs.comp_injective hinj).congr fun _ ↦ rfl
    have h1_le : ∀ n : ℕ, |(μ (n + 1) : ℝ)| ≤ 1 := fun n ↦ by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n + 1)
    have hmu_le : ∀ n : ℕ,
        ‖(μ (n + 1) : ℂ) * a ((n + 1) ^ s * (m + 1) ^ s)‖ ≤
          ‖a ((n + 1) ^ s * (m + 1) ^ s)‖ := fun n ↦ by
      rw [norm_mul, Complex.norm_intCast]
      calc
        |(μ (n + 1) : ℝ)| * ‖a ((n + 1) ^ s * (m + 1) ^ s)‖
          ≤ 1 * ‖a ((n + 1) ^ s * (m + 1) ^ s)‖ :=
            mul_le_mul_of_nonneg_right (h1_le n) (norm_nonneg _)
        _ = ‖a ((n + 1) ^ s * (m + 1) ^ s)‖ := one_mul _
    have hmu_abs : Summable (fun n : ℕ ↦ ‖(μ (n + 1) : ℂ) * a ((n + 1) ^ s * (m + 1) ^ s)‖) :=
      hrow_abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmu_le
    calc
      ‖∑' n : ℕ, (μ (n + 1) : ℂ) * a ((n + 1) ^ s * (m + 1) ^ s)‖
        ≤ ∑' n : ℕ, ‖(μ (n + 1) : ℂ) * a ((n + 1) ^ s * (m + 1) ^ s)‖ :=
            norm_tsum_le_tsum_norm
              (f := fun n : ℕ ↦ (μ (n + 1) : ℂ) * a ((n + 1) ^ s * (m + 1) ^ s)) hmu_abs
      _ ≤ ∑' n : ℕ, ‖a ((n + 1) ^ s * (m + 1) ^ s)‖ :=
            hmu_abs.tsum_le_tsum hmu_le hrow_abs
  have hsum_rows : Summable (fun m : ℕ ↦ ∑' n : ℕ, ‖a ((n + 1) ^ s * (m + 1) ^ s)‖) :=
    ha_swap.prod.congr fun _ ↦ rfl
  have hbound_prod :
      ∑' m : ℕ, ‖b ((m + 1) ^ s)‖ ≤ ∑' p : ℕ × ℕ, ‖a ((p.1 + 1) ^ s * (p.2 + 1) ^ s)‖ := by
    calc
      ∑' m : ℕ, ‖b ((m + 1) ^ s)‖ ≤ ∑' m : ℕ, ∑' n : ℕ, ‖a ((n + 1) ^ s * (m + 1) ^ s)‖ :=
          hb_abs.tsum_le_tsum hb_le hsum_rows
      _ = ∑' p : ℕ × ℕ, ‖a ((p.2 + 1) ^ s * (p.1 + 1) ^ s)‖ := by
          rw [← ha_swap.tsum_prod]
      _ = ∑' p : ℕ × ℕ, ‖a ((p.1 + 1) ^ s * (p.2 + 1) ^ s)‖ := by
          simpa only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] using
            (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦ ‖a ((p.1 + 1) ^ s * (p.2 + 1) ^ s)‖)
  have hterm_summ : Summable (fun n : ℕ ↦
      ‖b ((n + 1) ^ s) * Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ)‖) := by
    refine (hb_abs.mul_left (k ^ s : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, mul_comm (k ^ s : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa only [Nat.cast_pow] using
      Complex.norm_cohenRamanujanSum_le s k (((n + 1) ^ s : ℕ) : ℤ)
  calc
    ∑' n : ℕ, ‖b ((n + 1) ^ s) * Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ)‖
      ≤ ∑' n : ℕ, (k ^ s : ℝ) * ‖b ((n + 1) ^ s)‖ := by
        refine hterm_summ.tsum_le_tsum (fun n ↦ ?_) (hb_abs.mul_left (k ^ s : ℝ))
        rw [norm_mul, mul_comm (k ^ s : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simpa only [Nat.cast_pow] using
          Complex.norm_cohenRamanujanSum_le s k (((n + 1) ^ s : ℕ) : ℤ)
    _ = (k ^ s : ℝ) * ∑' n : ℕ, ‖b ((n + 1) ^ s)‖ := tsum_mul_left
    _ ≤ (k ^ s : ℝ) * ∑' p : ℕ × ℕ, ‖a ((p.1 + 1) ^ s * (p.2 + 1) ^ s)‖ :=
        mul_le_mul_of_nonneg_left hbound_prod (by positivity)

/-- **Repaired converse theorem** (`main.tex:237-239`): adding double absolute summability
`HasDoubleAbsConv s b` (omitted in the source statement) makes Hardy–Wright Möbius inversion
valid, yielding $b(k^s) = \sum_{n=1}^\infty \mu(n) a(n^s k^s)$ with absolute convergence for
all $k \ge 1$. -/
theorem crExpansion_converse_repaired {s : ℕ} (hs : 1 ≤ s) {f a b : ℕ → ℂ}
    (ha_supp : ∀ k : ℕ, 1 ≤ k → k ≠ core k ^ s → a k = 0)
    (hf_rec : ∀ k : ℕ, Squarefree k →
      f k = ∑ d ∈ k.divisors, ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * a (d ^ s))
    (hb_supp : ∀ n : ℕ, 1 ≤ n → n ≠ core n ^ s → b n = 0)
    (hb_conv : HasDoubleAbsConv s b)
    (hcr : ∀ k : ℕ, Squarefree k →
      (μ k : ℂ) * f k =
        ∑' n : ℕ, b ((n + 1) ^ s) * Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ)) :
    ∀ k : ℕ, 1 ≤ k →
      Summable (fun n : ℕ ↦ ‖(μ (n + 1) : ℂ) * a (((n + 1) * k) ^ s)‖) ∧
        b (k ^ s) = ∑' n : ℕ, (μ (n + 1) : ℂ) * a ((n + 1) ^ s * k ^ s) := by
  have hg_conv : HasDoubleProductSummable (fun k ↦ b (k ^ s)) :=
    (hasDoubleAbsConv_iff s b).mp hb_conv
  have hb_abs : Summable (fun n : ℕ ↦ ‖b ((n + 1) ^ s)‖) :=
    summable_norm_of_hasDoubleProductSummable hg_conv
  have hsq_eq : ∀ d : ℕ, Squarefree d → a (d ^ s) = ∑' m : ℕ, b (((m + 1) * d) ^ s) := by
    let tail : ℕ → ℂ := fun d ↦ ∑' m : ℕ, b (((m + 1) * d) ^ s)
    let lhs : ℕ → ℂ := fun d ↦ ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * a (d ^ s)
    let rhs : ℕ → ℂ := fun d ↦ ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * tail d
    have hsum_eq : ∀ k : ℕ, Squarefree k →
        ∑ d ∈ k.divisors, lhs d = ∑ d ∈ k.divisors, rhs d := by
      intro k hk
      have hsumm_d : ∀ d ∈ k.divisors, Summable (fun n : ℕ ↦
          if d ∣ n + 1 then ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * b ((n + 1) ^ s) else 0) := by
        intro d _
        refine Summable.of_norm ((hb_abs.mul_left ‖((d ^ s : ℕ) : ℂ) * (μ d : ℂ)‖).of_nonneg_of_le
          (fun _ ↦ norm_nonneg (_ : ℂ)) fun n ↦ ?_)
        split_ifs
        · rw [norm_mul]
        · simp only [norm_zero]
          positivity
      have hf_lhs : f k = ∑ d ∈ k.divisors, lhs d := hf_rec k hk
      have hf_rhs : f k = ∑ d ∈ k.divisors, rhs d := by
        calc
          f k = (μ k : ℂ) * ((μ k : ℂ) * f k) := by
              rw [← mul_assoc, moebius_cast_sq_of_squarefree hk, one_mul]
          _ = (μ k : ℂ) * ∑' n : ℕ, b ((n + 1) ^ s) *
                Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ) := by rw [hcr k hk]
          _ = ∑' n : ℕ, b ((n + 1) ^ s) *
                ((μ k : ℂ) * Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ)) := by
              rw [← tsum_mul_left]
              refine tsum_congr fun n ↦ by ring
          _ = ∑' n : ℕ, b ((n + 1) ^ s) *
                ∑ d ∈ k.divisors.filter (· ∣ n + 1), ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) := by
              refine tsum_congr fun n ↦ ?_
              rw [sum_divisors_core_pow_eval hs hk]
          _ = ∑' n : ℕ, ∑ d ∈ k.divisors,
                (if d ∣ n + 1 then ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * b ((n + 1) ^ s) else 0) := by
              refine tsum_congr fun n ↦ ?_
              rw [Finset.mul_sum, ← Finset.sum_filter]
              refine Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
          _ = ∑ d ∈ k.divisors, ∑' n : ℕ,
                (if d ∣ n + 1 then ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * b ((n + 1) ^ s) else 0) :=
              Summable.tsum_finsetSum hsumm_d
          _ = ∑ d ∈ k.divisors, rhs d := by
              refine Finset.sum_congr rfl fun d hd ↦ ?_
              dsimp only [rhs, tail]
              have hpull : (fun n : ℕ ↦
                    if d ∣ n + 1 then ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * b ((n + 1) ^ s) else 0) =
                  fun n : ℕ ↦ ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) *
                    (if d ∣ n + 1 then b ((n + 1) ^ s) else 0) := by
                ext n; split_ifs <;> ring
              rw [tsum_congr fun n ↦ congrFun hpull n, tsum_mul_left,
                tsum_ite_dvd_eq (h := fun x ↦ b (x ^ s)) (Nat.pos_of_mem_divisors hd)]
      exact hf_lhs.symm.trans hf_rhs
    intro d hd
    have hd_sq : Squarefree d := hd
    let L : ℕ → ℂ := fun k ↦ ∑ e ∈ k.divisors, lhs e
    let R : ℕ → ℂ := fun k ↦ ∑ e ∈ k.divisors, rhs e
    have hL := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := lhs) (g := L)).mp
      (fun _ _ ↦ rfl) d (Nat.pos_of_ne_zero hd_sq.ne_zero)
    have hR := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := rhs) (g := R)).mp
      (fun _ _ ↦ rfl) d (Nat.pos_of_ne_zero hd_sq.ne_zero)
    rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ (μ x : ℂ) * L y)] at hL
    rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ (μ x : ℂ) * R y)] at hR
    have hLR : ∑ e ∈ d.divisors, (μ (d / e) : ℂ) * L e =
        ∑ e ∈ d.divisors, (μ (d / e) : ℂ) * R e := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he_sq : Squarefree e := hd_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)
      dsimp only [L, R]
      rw [hsum_eq e he_sq]
    have hlhs_eq : lhs d = rhs d := hL.symm.trans (hLR.trans hR)
    have hd_pow0 : ((d ^ s : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero s hd_sq.ne_zero)
    have hmu0 : (μ d : ℂ) ≠ 0 := by
      intro h0
      have h1 := moebius_cast_sq_of_squarefree hd_sq
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    exact mul_left_cancel₀ (mul_ne_zero hd_pow0 hmu0) hlhs_eq
  have hall_eq : ∀ d : ℕ, 1 ≤ d → a (d ^ s) = ∑' m : ℕ, b (((m + 1) * d) ^ s) := by
    intro d hd
    by_cases hsq : Squarefree d
    · exact hsq_eq d hsq
    · have hne : d ^ s ≠ core (d ^ s) ^ s := fun heq ↦ hsq ((pow_eq_core_pow_iff hs).mp heq)
      rw [ha_supp (d ^ s) (Nat.one_le_pow s d hd) hne]
      have hzero : ∀ m : ℕ, b (((m + 1) * d) ^ s) = 0 := fun m ↦ by
        have hmd_nsq : ¬ Squarefree ((m + 1) * d) := fun h ↦
          hsq (h.squarefree_of_dvd (dvd_mul_left d (m + 1)))
        have hmd_ne : ((m + 1) * d) ^ s ≠ core (((m + 1) * d) ^ s) ^ s :=
          fun heq ↦ hmd_nsq ((pow_eq_core_pow_iff hs).mp heq)
        exact hb_supp _ (Nat.one_le_pow s ((m + 1) * d) (Nat.mul_pos (by omega) hd)) hmd_ne
      symm
      simp_rw [hzero]
      exact tsum_zero
  intro k hk
  have hback := hardy_wright_inversion_backward hg_conv hall_eq hk
  refine ⟨hback.1, ?_⟩
  rw [hback.2]
  exact tsum_congr fun n ↦ by rw [mul_pow]

end SufficientAndConverse

end Papers.arxiv_2312_05938
