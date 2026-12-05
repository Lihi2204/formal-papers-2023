module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritik Jain, Han-Bom Moon, Peter Wu,
   "Distribution of the number of zeros of polynomials over a finite field", arXiv:2308.14580,
   https://arxiv.org/abs/2308.14580, DOI: https://doi.org/10.2140/involve.2025.18.707. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2308_14580.SquarefreeZeros

import Papers.arxiv_2308_14580.AffineMean
import Papers.arxiv_2308_14580.UniformMoments
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Prime-power modular zero counts, variance, and divisibility (`arXiv:2308.14580`, Section 5)

Formalization of the prime-power conjecture, finite-ring degree stabilization, and zero-count
divisibility observation in Section 5 (`\label{conj: primepower}`, Observation at lines 601–603)
of *Distribution of the number of zeros of polynomials over a finite field* (`arXiv:2308.14580`):

1. Proof under standard Lean axioms of all three parts of `\label{conj: primepower}`:
   - expectation `(p ^ k : ℝ) ^ ((n : ℤ) - 1)` (`(p ^ k : ℝ) ^ (n - 1)` for `1 ≤ n`),
   - univariate variance `(k : ℝ) * (1 - 1 / (p : ℝ))` generalizing `d > 1` to the sharp bound
     `1 ≤ d` (accompanied by a `d = 0` sharpness check at `p = 2, k = 2`, where the variance is
     `3 ≠ 1`), and
   - degree stabilization (`IdentDistrib`) over every finite commutative ring `R`, specialized to
     `ZMod (p ^ k)`.
2. Proof under standard Lean axioms of the repaired divisibility Observation (lines 601–603):
   for prime `p`, `2 ≤ k`, and `1 ≤ n`, `p ^ (n - 1) ∣ evalZeroCount f` for every
   `f : MvPolynomial (Fin n) (ZMod (p ^ k))`, hence `P(evalZeroCount f = β) = 0` whenever
   `¬ (p ^ (n - 1) ∣ β)`, together with a compiling `k = 1` disproof (`X 0 * X 1` over `ZMod 2`).
3. Joint intended-domain non-vacuity witness on `ZMod 4` and `ZMod 9` (`n = 2, d = 2`).

## Main declarations

- `Papers.arxiv_2308_14580.expectation_evalZeroCount_zmod_prime_pow`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_zmod_prime_pow_of_pos`,
  `Papers.arxiv_2308_14580.variance_rootCount_degreeLE_zmod_prime_pow`,
  `Papers.arxiv_2308_14580.variance_evalZeroCount_restrictDegree_zmod_prime_pow`,
  `Papers.arxiv_2308_14580.variance_rootCount_degreeLE_zero_zmod_prime_pow_ne`,
  `Papers.arxiv_2308_14580.exists_stabilized_degree_evalZeroCount`,
  `Papers.arxiv_2308_14580.exists_stabilized_degree_evalZeroCount_zmod_prime_pow`
- `Papers.arxiv_2308_14580.dvd_evalZeroCount_zmod_prime_pow`,
  `Papers.arxiv_2308_14580.observation_prime_power_k_one_disproof`,
  `Papers.arxiv_2308_14580.probReal_evalZeroCount_zmod_pow_eq_zero_of_not_dvd`,
  `Papers.arxiv_2308_14580.probReal_evalZeroCount_zmod_pow_ne_zero_imp_dvd`,
  `Papers.arxiv_2308_14580.primePowerZeros_witness`

## Source correspondence

`Probability_distribution.tex` (Section 5, lines 575–609):
- `\label{conj: primepower}`: `expectation_evalZeroCount_zmod_prime_pow`,
  `expectation_evalZeroCount_zmod_prime_pow_of_pos`,
  `variance_rootCount_degreeLE_zmod_prime_pow`,
  `variance_evalZeroCount_restrictDegree_zmod_prime_pow`,
  `variance_rootCount_degreeLE_zero_zmod_prime_pow_ne`,
  `exists_stabilized_degree_evalZeroCount`,
  `exists_stabilized_degree_evalZeroCount_zmod_prime_pow`.
- Observation (lines 601–603) and `\label{fig:newpic2}`: `dvd_evalZeroCount_zmod_prime_pow`,
  `observation_prime_power_k_one_disproof`, `probReal_evalZeroCount_zmod_pow_eq_zero_of_not_dvd`,
  `probReal_evalZeroCount_zmod_pow_ne_zero_imp_dvd`, `primePowerZeros_witness`.

## Formalization Notes

Observation (lines 601–603, immediately following `"For n ≥ 1 variables"` on line 599) omits
`2 ≤ k`: at `k = 1` (`m = 2, n = 2, d = 1`), `X 0 * X 1` has `3` zeros while `2 ∣ 3` fails
(`observation_prime_power_k_one_disproof`), and at `k = 0` (`m = 1`), `K_{n,d}^1 = 1`
deterministically. Under `2 ≤ k` and `1 ≤ n`, `p ^ (n - 1) ∣ evalZeroCount f`
(`dvd_evalZeroCount_zmod_prime_pow`). See Erratum 5 in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_14580

open MeasureTheory MvPolynomial ProbabilityTheory
open scoped FiniteFieldPolyZeros

/-! ### 1. Prime-power expectation and univariate variance -/

/-- Expected number of affine zeros in `(ZMod (p ^ k)) ^ n` of a uniform random polynomial in
`MvPolynomial.restrictDegree (Fin n) (ZMod (p ^ k)) d` for prime `p`. -/
theorem expectation_evalZeroCount_zmod_prime_pow {n p k d : ℕ} (hp : p.Prime) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod (p ^ k)) d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] = ((p ^ k : ℕ) : ℝ) ^ ((n : ℤ) - 1) :=
  expectation_evalZeroCount_zmod (pow_ne_zero k hp.ne_zero)

/-- For `1 ≤ n` and prime `p`, the expected number of affine zeros in `(ZMod (p ^ k)) ^ n` is
`((p ^ k : ℕ) : ℝ) ^ (n - 1)`. -/
theorem expectation_evalZeroCount_zmod_prime_pow_of_pos {n p k d : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod (p ^ k)) d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] = ((p ^ k : ℕ) : ℝ) ^ (n - 1) :=
  expectation_evalZeroCount_zmod_of_pos (pow_ne_zero k hp.ne_zero) hn

private lemma identDistrib_evalZeroCount_rootCount_commRing (R : Type*) [CommRing R] (d : ℕ) :
    IdentDistrib
      (fun p : restrictDegree (Fin 1) R d ↦ evalZeroCount p.1)
      (fun f : Polynomial.degreeLE R d ↦ rootCount f.1)
      (uniformOn Set.univ) (uniformOn Set.univ) := by
  refine identDistrib_of_equiv_uniformOn_univ
    (restrictDegreeFinOneLinearEquiv R d).toEquiv _ _ fun p ↦ ?_
  change rootCount (restrictDegreeFinOneLinearEquiv R d p : Polynomial R) = _
  rw [evalZeroCount_uniqueAlgEquiv, coe_restrictDegreeFinOneLinearEquiv]

private lemma expectation_rootCount_degreeLE_commRing (R : Type*) [CommRing R] [Finite R] (d : ℕ) :
    (uniformOn (Set.univ : Set (Polynomial.degreeLE R d)))[fun f ↦
        (rootCount f.1 : ℝ)] = (1 : ℝ) := by
  have hident := (identDistrib_evalZeroCount_rootCount_commRing R d).comp
    (by fun_prop : Measurable (Nat.cast : ℕ → ℝ))
  simpa only [Function.comp_def] using hident.integral_eq.symm.trans
    (expectation_evalZeroCount_restrictDegree_fin_one (d := d) (R := R))

private def pairEvalHom (R : Type*) [CommRing R] (d : ℕ) (x y : R) :
    Polynomial.degreeLE R d →+ R × R where
  toFun f := (f.1.eval x, f.1.eval y)
  map_zero' := by simp
  map_add' _ _ := by simp

private lemma mem_range_pairEvalHom_degreeLE {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (x y : R) (uv : R × R) :
    uv ∈ (pairEvalHom R d x y).range ↔ uv.2 - uv.1 ∈ Ideal.span ({y - x} : Set R) := by
  rcases uv with ⟨u, v⟩
  simp only [AddMonoidHom.mem_range, Ideal.mem_span_singleton]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h1 := congrArg Prod.fst hf
    have h2 := congrArg Prod.snd hf
    dsimp [pairEvalHom] at h1 h2
    rw [← h1, ← h2]
    exact Polynomial.sub_dvd_eval_sub y x f.1
  · let g : Polynomial R := Polynomial.C (u - c * x) + Polynomial.C c * Polynomial.X
    have hg_mem : g ∈ Polynomial.degreeLE R d := Polynomial.mem_degreeLE.mpr
      ((Polynomial.degree_add_le _ _).trans (max_le
        (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le d)))
        ((by simpa only [pow_one] using Polynomial.degree_C_mul_X_pow_le 1 c :
          (Polynomial.C c * Polynomial.X).degree ≤ ((1 : ℕ) : WithBot ℕ)).trans
          (WithBot.coe_le_coe.mpr hd))))
    refine ⟨⟨g, hg_mem⟩, Prod.ext (by simp [pairEvalHom, g, sub_add_cancel]) ?_⟩
    simp only [pairEvalHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, g, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    calc u - c * x + c * y = u + (y - x) * c := by ring
      _ = u + (v - u) := by rw [hc]
      _ = v := add_sub_cancel u v

private lemma dvd_mul_iff_div_gcd_dvd (c a m : ℕ) (hm : 0 < m) :
    m ∣ c * a ↔ (m / Nat.gcd a m) ∣ c := by
  let g := Nat.gcd a m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hm
  have hm_eq : m = g * (m / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a m)).symm
  have ha_eq : a = g * (a / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a m)).symm
  calc m ∣ c * a ↔ g * (m / g) ∣ c * (g * (a / g)) := by nth_rw 1 [hm_eq]; nth_rw 1 [ha_eq]
    _ ↔ (m / g) ∣ c * (a / g) := by
        rw [show c * (g * (a / g)) = g * (c * (a / g)) by ring, Nat.mul_dvd_mul_iff_left hg_pos]
    _ ↔ (m / g) ∣ c := (Nat.coprime_div_gcd_div_gcd hg_pos).symm.dvd_mul_right

private lemma card_range_pairEvalHom_zmod {m d : ℕ} (hm : m ≠ 0) (hd : 1 ≤ d) (x y : ZMod m) :
    Nat.card (pairEvalHom (ZMod m) d x y).range = m * (m / Nat.gcd (y - x).val m) := by
  let _ : NeZero m := ⟨hm⟩
  let a : ZMod m := y - x
  let φ : ZMod m →+ ZMod m :=
    { toFun := fun c ↦ c * a
      map_zero' := zero_mul a
      map_add' := fun c₁ c₂ ↦ add_mul c₁ c₂ a }
  have hrange : (pairEvalHom (ZMod m) d x y).range ≃ ZMod m × φ.range :=
    ⟨fun uv ↦ ⟨uv.1.1, ⟨uv.1.2 - uv.1.1, by
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
          ((mem_range_pairEvalHom_degreeLE hd x y uv.1).mp uv.2)
        exact ⟨c, by simpa [φ, mul_comm] using hc.symm⟩⟩⟩,
     fun uw ↦ ⟨(uw.1, uw.1 + uw.2.1),
        (mem_range_pairEvalHom_degreeLE hd x y (uw.1, uw.1 + uw.2.1)).mpr (by
          obtain ⟨c, hc⟩ := uw.2.2
          refine Ideal.mem_span_singleton.mpr ⟨c, ?_⟩
          dsimp [φ] at hc
          rw [add_sub_cancel_left, ← hc, mul_comm])⟩,
     fun uv ↦ Subtype.ext (Prod.ext rfl (add_sub_cancel uv.1.1 uv.1.2)),
     fun uw ↦ Prod.ext rfl (Subtype.ext (add_sub_cancel_left uw.1 uw.2.1))⟩
  let g : ℕ := Nat.gcd a.val m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a.val (Nat.pos_of_ne_zero hm)
  have hgm : g ∣ m := Nat.gcd_dvd_right a.val m
  have hq_mul : (m / g) * g = m := Nat.div_mul_cancel hgm
  have hq_pos : 0 < m / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hgm) hg_pos
  have hker_iff (c : ZMod m) : c ∈ φ.ker ↔ (m / g) ∣ c.val := by
    rw [AddMonoidHom.mem_ker]
    change c * a = 0 ↔ _
    conv_lhs => rw [← ZMod.natCast_zmod_val c, ← ZMod.natCast_zmod_val a, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff]
    exact dvd_mul_iff_div_gcd_dvd c.val a.val m (Nat.pos_of_ne_zero hm)
  let eKer : φ.ker ≃ Fin g :=
    ⟨fun c ↦ ⟨c.1.val / (m / g), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq c.1.val_lt hq_mul.symm)⟩,
     fun j ↦ ⟨((m / g) * j.1 : ℕ), (hker_iff _).mpr (by
       rw [ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_left j.2 hq_pos).trans_eq hq_mul)]
       exact dvd_mul_right _ _)⟩,
     fun c ↦ Subtype.ext (by
       dsimp only
       rw [Nat.mul_div_cancel' ((hker_iff c.1).mp c.2), ZMod.natCast_zmod_val]),
     fun j ↦ Fin.ext (by
       dsimp only
       rw [ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_left j.2 hq_pos).trans_eq hq_mul),
         Nat.mul_div_cancel_left j.1 hq_pos])⟩
  have hmul : g * Nat.card φ.range = m := by
    have h := AddSubgroup.card_ker_mul_card_range φ
    rwa [Nat.card_congr eKer, Nat.card_fin, Nat.card_zmod] at h
  have hrange_card : Nat.card φ.range = m / g := by
    have hdiv : g * Nat.card φ.range / g = m / g := congrArg (· / g) hmul
    rwa [Nat.mul_div_cancel_left _ hg_pos] at hdiv
  rw [Nat.card_congr hrange, Nat.card_prod, Nat.card_zmod, hrange_card]

private lemma sum_gcd_range_prime_pow (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (∑ n ∈ Finset.range (p ^ k), (Nat.gcd n (p ^ k) : ℝ)) =
      (p : ℝ) ^ k * (1 + (k : ℝ) * (1 - 1 / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (p ^ (k + 1)))
      (fun n ↦ p ∣ n) (fun n ↦ (Nat.gcd n (p ^ (k + 1)) : ℝ))
    have himg : (Finset.range (p ^ (k + 1))).filter (fun n ↦ p ∣ n) =
        (Finset.range (p ^ k)).image (p * ·) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      exact ⟨fun ⟨hlt, q, hq⟩ ↦ ⟨q, Nat.lt_of_mul_lt_mul_left
          (lt_of_lt_of_eq (hq ▸ hlt) (pow_succ' p k)), hq.symm⟩,
        fun ⟨q, hq, hqn⟩ ↦ ⟨hqn ▸ by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left hq hp.pos,
          q, hqn.symm⟩⟩
    have hdvd_sum : (∑ n ∈ (Finset.range (p ^ (k + 1))).filter (fun n ↦ p ∣ n),
        (Nat.gcd n (p ^ (k + 1)) : ℝ)) =
        (p : ℝ) * ∑ q ∈ Finset.range (p ^ k), (Nat.gcd q (p ^ k) : ℝ) := by
      rw [himg, Finset.sum_image (fun a _ b _ h ↦ mul_left_cancel₀ hp.ne_zero h), Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [pow_succ', Nat.gcd_mul_left, Nat.cast_mul]
    have hndvd_sum : (∑ n ∈ (Finset.range (p ^ (k + 1))).filter (fun n ↦ ¬ p ∣ n),
        (Nat.gcd n (p ^ (k + 1)) : ℝ)) = (p : ℝ) ^ (k + 1) - (p : ℝ) ^ k := by
      have hterm : ∑ n ∈ (Finset.range (p ^ (k + 1))).filter (fun n ↦ ¬ p ∣ n),
          (Nat.gcd n (p ^ (k + 1)) : ℝ) =
          ((Finset.range (p ^ (k + 1))).filter (fun n ↦ ¬ p ∣ n)).card := by
        rw [← nsmul_one, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [((hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hn).2).symm.pow_right
          (k + 1)).gcd_eq_one, Nat.cast_one]
      have hpart := @Finset.card_filter_add_card_filter_not _
        (Finset.range (p ^ (k + 1))) (fun n ↦ p ∣ n) _
      rw [Finset.card_range, himg, Finset.card_image_of_injective _
        (mul_right_injective₀ hp.ne_zero), Finset.card_range] at hpart
      rw [hterm, Nat.eq_sub_of_add_eq' hpart,
        Nat.cast_sub (Nat.pow_le_pow_right hp.pos (Nat.le_succ k)), Nat.cast_pow, Nat.cast_pow]
    rw [← hsplit, hdvd_sum, hndvd_sum, ih, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hp_pos.ne']
    ring

/-- Univariate variance over `ZMod (p ^ k)`: for prime `p`, `k : ℕ`, and `1 ≤ d`, the variance of
`rootCount` on `Polynomial.degreeLE (ZMod (p ^ k)) d` is `(k : ℝ) * (1 - 1 / (p : ℝ))`. -/
theorem variance_rootCount_degreeLE_zmod_prime_pow (p k d : ℕ) (hp : p.Prime) (hd : 1 ≤ d) :
    Var[fun f : Polynomial.degreeLE (ZMod (p ^ k)) d ↦ (rootCount f.1 : ℝ);
        uniformOn Set.univ] = (k : ℝ) * (1 - 1 / (p : ℝ)) := by
  let m := p ^ k
  have hm : m ≠ 0 := pow_ne_zero k hp.ne_zero
  let _ : NeZero m := ⟨hm⟩
  let _ := instIsProbabilityMeasure_uniformOn_univ (Ω := Polynomial.degreeLE (ZMod m) d)
  rw [variance_natCast_eq_sub_of_finite (measurable_of_finite _).aemeasurable,
    expectation_rootCount_degreeLE_commRing (ZMod m) d]
  have hsq : (fun f : Polynomial.degreeLE (ZMod m) d ↦ (rootCount f.1 : ℝ) ^ 2) =
      fun f ↦ (Nat.card {xy : ZMod m × ZMod m // f.1.eval xy.1 = 0 ∧ f.1.eval xy.2 = 0} : ℝ) := by
    ext f
    have e : {xy : ZMod m × ZMod m // f.1.eval xy.1 = 0 ∧ f.1.eval xy.2 = 0} ≃
        {x : ZMod m // f.1.eval x = 0} × {y : ZMod m // f.1.eval y = 0} :=
      ⟨fun xy ↦ ⟨⟨xy.1.1, xy.2.1⟩, ⟨xy.1.2, xy.2.2⟩⟩,
       fun xy ↦ ⟨(xy.1.1, xy.2.1), ⟨xy.1.2, xy.2.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [rootCount_def, Nat.card_congr e, Nat.card_prod, Nat.cast_mul, sq]
  have hE2 : (uniformOn (Set.univ : Set (Polynomial.degreeLE (ZMod m) d)))[fun f ↦
      (rootCount f.1 : ℝ) ^ 2] = 1 + (k : ℝ) * (1 - 1 / (p : ℝ)) := by
    rw [hsq, expectation_card_fiber_uniformOn_univ]
    have hterm (xy : ZMod m × ZMod m) :
        (uniformOn (Set.univ : Set (Polynomial.degreeLE (ZMod m) d))).real
            {f | f.1.eval xy.1 = 0 ∧ f.1.eval xy.2 = 0} =
          (Nat.gcd (xy.2 - xy.1).val m : ℝ) / (m : ℝ) ^ 2 := by
      have hset : {f : Polynomial.degreeLE (ZMod m) d | f.1.eval xy.1 = 0 ∧ f.1.eval xy.2 = 0} =
          {f | pairEvalHom (ZMod m) d xy.1 xy.2 f = 0} := by
        ext f
        simp [pairEvalHom, Prod.ext_iff]
      rw [hset, uniformOn_univ_ker_addMonoidHom (pairEvalHom (ZMod m) d xy.1 xy.2),
        card_range_pairEvalHom_zmod hm hd xy.1 xy.2]
      have hg_pos : (0 : ℝ) < Nat.gcd (xy.2 - xy.1).val m :=
        Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hm))
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      rw [Nat.cast_mul, Nat.cast_div (Nat.gcd_dvd_right _ _) hg_pos.ne']
      field_simp [hg_pos.ne', hm_pos.ne']
    have hshift (x : ZMod m) : ∑ y : ZMod m, (Nat.gcd (y - x).val m : ℝ) / (m : ℝ) ^ 2 =
        ∑ z : ZMod m, (Nat.gcd z.val m : ℝ) / (m : ℝ) ^ 2 :=
      Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ ↦ rfl
    simp_rw [hterm, Fintype.sum_prod_type, hshift, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, ← Finset.sum_div]
    have hsum_zmod : (∑ z : ZMod m, (Nat.gcd z.val m : ℝ)) =
        ∑ n ∈ Finset.range (p ^ k), (Nat.gcd n (p ^ k) : ℝ) :=
      Finset.sum_bij (fun z _ ↦ z.val) (fun z _ ↦ Finset.mem_range.mpr z.val_lt)
        (fun _ _ _ _ h ↦ ZMod.val_injective m h)
        (fun n hn ↦ ⟨n, Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
        fun _ _ ↦ rfl
    rw [hsum_zmod, sum_gcd_range_prime_pow p hp k]
    have hp0 : ((p : ℝ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [show (m : ℝ) = (p : ℝ) ^ k by simp [m]]
    field_simp [hp0]
  rw [hE2]
  ring

/-- Multivariate `n = 1` variance over `ZMod (p ^ k)`: for prime `p`, `k : ℕ`, and `1 ≤ d`, the
variance of `evalZeroCount` on `MvPolynomial.restrictDegree (Fin 1) (ZMod (p ^ k)) d` is
`(k : ℝ) * (1 - 1 / (p : ℝ))`. -/
theorem variance_evalZeroCount_restrictDegree_zmod_prime_pow (p k d : ℕ) (hp : p.Prime)
    (hd : 1 ≤ d) :
    Var[fun f : restrictDegree (Fin 1) (ZMod (p ^ k)) d ↦
        (evalZeroCount f.1 : ℝ); uniformOn Set.univ] = (k : ℝ) * (1 - 1 / (p : ℝ)) := by
  have hident := (identDistrib_evalZeroCount_rootCount_commRing (ZMod (p ^ k)) d).comp
    (by fun_prop : Measurable (Nat.cast : ℕ → ℝ))
  simpa only [Function.comp_def] using
    hident.variance_eq.trans (variance_rootCount_degreeLE_zmod_prime_pow p k d hp hd)

/-- Sharpness check for the generalized `1 ≤ d` bound in
`variance_rootCount_degreeLE_zmod_prime_pow`: at `d = 0` with `p = 2, k = 2` (`m = 4`), the
variance of `rootCount` on `Polynomial.degreeLE (ZMod 4) 0` is `3 ≠ 1`. -/
theorem variance_rootCount_degreeLE_zero_zmod_prime_pow_ne :
    Var[fun f : Polynomial.degreeLE (ZMod (2 ^ 2)) (0 : ℕ) ↦ (rootCount f.1 : ℝ);
        uniformOn Set.univ] = (3 : ℝ) ∧
      Var[fun f : Polynomial.degreeLE (ZMod (2 ^ 2)) (0 : ℕ) ↦ (rootCount f.1 : ℝ);
          uniformOn Set.univ] ≠ (2 : ℝ) * (1 - 1 / (2 : ℝ)) := by
  let _ : NeZero (2 ^ 2) := ⟨by decide⟩
  let _ :=
    instIsProbabilityMeasure_uniformOn_univ (Ω := Polynomial.degreeLE (ZMod (2 ^ 2)) (0 : ℕ))
  let eqv : Polynomial.degreeLE (ZMod (2 ^ 2)) (0 : ℕ) ≃ ZMod (2 ^ 2) :=
    (degreeLELinearEquiv (ZMod (2 ^ 2)) 0).toEquiv.trans (Equiv.funUnique (Fin 1) (ZMod (2 ^ 2)))
  have heqv (f : Polynomial.degreeLE (ZMod (2 ^ 2)) (0 : ℕ)) : f.1 = Polynomial.C (eqv f) := by
    rw [show eqv f = f.1.coeff 0 by simp [eqv]]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero
      (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp f.2)))
  have hrc (f : Polynomial.degreeLE (ZMod (2 ^ 2)) (0 : ℕ)) :
      rootCount f.1 = if eqv f = 0 then 4 else 0 := by
    rw [heqv f]
    split_ifs with h0
    · rw [h0, map_zero, rootCount_zero, Nat.card_zmod]
      norm_num
    · rw [rootCount_def]
      exact @Nat.card_of_isEmpty _ ⟨fun x ↦ h0 (by simpa using x.2)⟩
  have hid := identDistrib_of_equiv_uniformOn_univ eqv (fun f ↦ (rootCount f.1 : ℝ))
    (fun c : ZMod (2 ^ 2) ↦ ((if c = 0 then 4 else 0 : ℕ) : ℝ)) fun f ↦ by simp [hrc f]
  have hVar : Var[fun f : Polynomial.degreeLE (ZMod (2 ^ 2)) (0 : ℕ) ↦
      (rootCount f.1 : ℝ); uniformOn Set.univ] = 3 := by
    rw [hid.variance_eq]
    let _ := instIsProbabilityMeasure_uniformOn_univ (Ω := ZMod (2 ^ 2))
    rw [variance_natCast_eq_sub_of_finite (measurable_of_finite _).aemeasurable,
      show (fun c : ZMod (2 ^ 2) ↦ ((if c = 0 then 4 else 0 : ℕ) : ℝ) ^ 2) =
        fun c : ZMod (2 ^ 2) ↦ ((if c = 0 then 16 else 0 : ℕ) : ℝ) from
        funext fun c ↦ by split_ifs <;> norm_num,
      expectation_natCast_uniformOn_univ, expectation_natCast_uniformOn_univ,
      Finset.sum_eq_single (0 : ZMod (2 ^ 2)), Finset.sum_eq_single (0 : ZMod (2 ^ 2))]
    · simp [ZMod.card]
      norm_num
    all_goals simp
  exact ⟨hVar, by rw [hVar]; norm_num⟩

/-! ### 2. Degree stabilization over finite commutative rings -/

/-- Degree stabilization for arbitrary finite commutative rings: for every finite commutative ring
`R` and every `n : ℕ`, there exists `D : ℕ` such that for all `d ≥ D`, `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin n) R d` has the same distribution as at `D`. -/
theorem exists_stabilized_degree_evalZeroCount (n : ℕ) (R : Type*) [CommRing R] [Finite R] :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      IdentDistrib
        (fun f : restrictDegree (Fin n) R d ↦ evalZeroCount f.1)
        (fun f : restrictDegree (Fin n) R D ↦ evalZeroCount f.1)
        (uniformOn Set.univ) (uniformOn Set.univ) := by
  classical
  let ev (d : ℕ) : restrictDegree (Fin n) R d →+ ((Fin n → R) → R) :=
    { toFun := fun f x ↦ eval x f.1
      map_zero' := by ext x; simp
      map_add' := fun f g ↦ by ext x; simp }
  let G (d : ℕ) : AddSubgroup ((Fin n → R) → R) := (ev d).range
  let S : Finset ℕ := (Finset.range (Nat.card ((Fin n → R) → R) + 1)).filter
    fun k ↦ ∃ d : ℕ, Nat.card (G d) = k
  have hS_ne : S.Nonempty := ⟨Nat.card (G 0), Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finite.card_subtype_le _)), 0, rfl⟩⟩
  obtain ⟨D, hD⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  refine ⟨D, fun d hDd ↦ ?_⟩
  have hle : G D ≤ G d := fun _ ⟨f, hf⟩ ↦ ⟨⟨f.1, (mem_restrictDegree _ _ _).mpr
    fun s hs i ↦ ((mem_restrictDegree _ _ _).mp f.2 s hs i).trans hDd⟩, hf⟩
  have hcard_le : Nat.card (G d) ≤ Nat.card (G D) := by
    rw [hD]
    exact Finset.le_max' S _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finite.card_subtype_le _)), d, rfl⟩)
  have hG_eq : G d = G D := by
    have hncard : (G d : Set ((Fin n → R) → R)).ncard ≤ (G D : Set ((Fin n → R) → R)).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact hcard_le
    exact (SetLike.coe_set_eq.mp (Set.eq_of_subset_of_ncard_le hle hncard (Set.toFinite _))).symm
  let _ : MeasurableSpace ((Fin n → R) → R) := ⊤
  let _ : DiscreteMeasurableSpace ((Fin n → R) → R) := ⟨fun _ ↦ trivial⟩
  let zc : G D → ℕ := fun g ↦ Nat.card {x : Fin n → R // g.1 x = 0}
  let ψD : restrictDegree (Fin n) R D →+ G D := (ev D).rangeRestrict
  let ψd : restrictDegree (Fin n) R d →+ G D :=
    { toFun := fun f ↦ ⟨ev d f, hG_eq ▸ ⟨f, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero (ev d))
      map_add' := fun f₁ f₂ ↦ Subtype.ext (map_add (ev d) f₁ f₂) }
  have hsurjd : Function.Surjective ψd := fun ⟨g, hg⟩ ↦ by
    obtain ⟨f, hf⟩ := hG_eq.symm ▸ hg
    exact ⟨f, Subtype.ext hf⟩
  refine ⟨(measurable_of_finite _).aemeasurable, (measurable_of_finite _).aemeasurable, ?_⟩
  rw [show (fun f : restrictDegree (Fin n) R d ↦ evalZeroCount f.1) = zc ∘ ψd from
      funext fun f ↦ evalZeroCount_def f.1,
    show (fun f : restrictDegree (Fin n) R D ↦ evalZeroCount f.1) = zc ∘ ψD from
      funext fun f ↦ evalZeroCount_def f.1,
    ← Measure.map_map (measurable_of_finite zc) (measurable_of_finite ψd),
    ← Measure.map_map (measurable_of_finite zc) (measurable_of_finite ψD),
    uniformOn_map_surjective_addMonoidHom ψd hsurjd,
    uniformOn_map_surjective_addMonoidHom ψD (ev D).rangeRestrict_surjective]

/-- Degree stabilization over `ZMod (p ^ k)`: for prime `p` and any `n, k : ℕ`, the law of
`evalZeroCount` on `MvPolynomial.restrictDegree (Fin n) (ZMod (p ^ k)) d` stabilizes for large
`d`. -/
theorem exists_stabilized_degree_evalZeroCount_zmod_prime_pow (n p k : ℕ) (hp : p.Prime) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      IdentDistrib
        (fun f : restrictDegree (Fin n) (ZMod (p ^ k)) d ↦ evalZeroCount f.1)
        (fun f : restrictDegree (Fin n) (ZMod (p ^ k)) D ↦ evalZeroCount f.1)
        (uniformOn Set.univ) (uniformOn Set.univ) := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  exact exists_stabilized_degree_evalZeroCount n (ZMod (p ^ k))

/-! ### 3. Prime-power divisibility observation and `k = 1` disproof (lines 601–603) -/

private lemma eval_add_mul_of_sq_eq_zero {n : ℕ} {R : Type*} [CommRing R] {q : R}
    (hq : q * q = 0) (x c : Fin n → R) (f : MvPolynomial (Fin n) R) :
    eval (fun i ↦ x i + q * c i) f = eval x f + q * ∑ i : Fin n, eval x (pderiv i f) * c i := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f₁ f₂ hf₁ hf₂ =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [hf₁, hf₂]
    ring
  | mul_X f j hf =>
    have hX : ∑ i : Fin n, eval x (pderiv i (X j)) * c i = c j := by
      rw [Finset.sum_eq_single j]
      · rw [pderiv_X_self, map_one, one_mul]
      · intro i _ hij
        rw [pderiv_X_of_ne hij.symm, map_zero, zero_mul]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    simp only [map_mul, eval_X, pderiv_mul, map_add]
    rw [hf]
    have hsum : ∑ i : Fin n, (eval x (pderiv i f) * x j + eval x f * eval x (pderiv i (X j))) *
        c i = (∑ i : Fin n, eval x (pderiv i f) * c i) * x j + eval x f * c j := by
      calc _ = ∑ i : Fin n, (eval x (pderiv i f) * c i * x j +
            eval x f * (eval x (pderiv i (X j)) * c i)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hX]
    rw [hsum]
    calc (eval x f + q * ∑ i, eval x (pderiv i f) * c i) * (x j + q * c j)
        = eval x f * x j + q * ((∑ i, eval x (pderiv i f) * c i) * x j + eval x f * c j) +
            (q * q) * ((∑ i, eval x (pderiv i f) * c i) * c j) := by ring
      _ = _ := by rw [hq, zero_mul, add_zero]

private lemma card_hyperplane_dvd_field {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hn : 1 ≤ n) (a : Fin n → F) (b : F) :
    Fintype.card F ^ (n - 1) ∣ Nat.card {u : Fin n → F // ∑ i : Fin n, a i * u i = b} := by
  classical
  by_cases ha : a = 0
  · subst ha
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    by_cases hb : b = 0
    · subst hb
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ rfl), Nat.card_fun,
        Nat.card_fin, Nat.card_eq_fintype_card, show Fintype.card F ^ n =
          Fintype.card F ^ (n - 1) * Fintype.card F by rw [← pow_succ, Nat.sub_add_cancel hn]]
      exact dvd_mul_right _ _
    · have hempty : IsEmpty {u : Fin n → F // (0 : F) = b} := ⟨fun u ↦ hb u.2.symm⟩
      rw [Nat.card_of_isEmpty]
      exact dvd_zero _
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
    let L : (Fin n → F) →+ F :=
      { toFun := fun u ↦ ∑ i : Fin n, a i * u i
        map_zero' := by simp
        map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib] }
    have hsurj : Function.Surjective L := fun y ↦ ⟨Pi.single i₀ (y * (a i₀)⁻¹), by
      dsimp [L]
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
        fun hi ↦ absurd (Finset.mem_univ i₀) hi]
      simp [mul_left_comm, mul_inv_cancel₀ hi₀]⟩
    have hmul := AddSubgroup.card_ker_mul_card_range L
    have hrange : Nat.card L.range = Fintype.card F :=
      (Nat.card_congr (Equiv.subtypeUnivEquiv hsurj)).trans Nat.card_eq_fintype_card
    have htot : Nat.card (Fin n → F) = Fintype.card F ^ (n - 1) * Fintype.card F := by
      rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hrange, htot] at hmul
    let x₀ : Fin n → F := (hsurj b).choose
    have hx₀ : L x₀ = b := (hsurj b).choose_spec
    let e : {u : Fin n → F // L u = b} ≃ L.ker :=
      ⟨fun u ↦ ⟨u.1 - x₀, by simp [AddMonoidHom.mem_ker, u.2, hx₀]⟩,
       fun k ↦ ⟨k.1 + x₀, by simp [AddMonoidHom.mem_ker.mp k.2, hx₀]⟩,
       fun u ↦ Subtype.ext (sub_add_cancel u.1 x₀),
       fun k ↦ Subtype.ext (add_sub_cancel_right k.1 x₀)⟩
    rw [show {u : Fin n → F // ∑ i : Fin n, a i * u i = b} = {u : Fin n → F // L u = b} from rfl,
      Nat.card_congr e, Nat.eq_of_mul_eq_mul_right Fintype.card_pos hmul]

private lemma dvd_prime_pow_mul_iff (p k r : ℕ) (hk : 1 ≤ k) (hp : 0 < p) :
    p ^ k ∣ p ^ (k - 1) * r ↔ p ∣ r := by
  have hqp : p ^ (k - 1) * p = p ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [← hqp, Nat.mul_dvd_mul_iff_left (pow_pos hp (k - 1))]

/-- Divisibility of modular zero counts: for prime `p`, `2 ≤ k`, and `1 ≤ n`, every multivariate
polynomial `f : MvPolynomial (Fin n) (ZMod (p ^ k))` has its zero count divisible by `p ^ (n - 1)`.
-/
theorem dvd_evalZeroCount_zmod_prime_pow {n p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (f : MvPolynomial (Fin n) (ZMod (p ^ k))) : p ^ (n - 1) ∣ evalZeroCount f := by
  classical
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let q : ℕ := p ^ (k - 1)
  have hq_ne : q ≠ 0 := pow_ne_zero (k - 1) hp.ne_zero
  let _ : NeZero q := ⟨hq_ne⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hqp : q * p = p ^ k := by
    dsimp [q]
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hq_sq_zero : (q : ZMod (p ^ k)) * (q : ZMod (p ^ k)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    dsimp [q]
    rw [← pow_add]
    exact pow_dvd_pow p (by omega)
  let π : ZMod (p ^ k) →+* ZMod q := ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod q)
  let δ : ZMod p → ZMod (p ^ k) := fun a ↦ ((q * a.val : ℕ) : ZMod (p ^ k))
  let x₀ : (Fin n → ZMod q) → (Fin n → ZMod (p ^ k)) := fun y i ↦ ((y i).val : ZMod (p ^ k))
  have hπ_x₀ (y : Fin n → ZMod q) (i : Fin n) : π (x₀ y i) = y i := by
    dsimp [x₀]
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hπ_δ (a : ZMod p) : π (δ a) = 0 := by
    dsimp [δ]
    rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  let fiberEquiv (y : Fin n → ZMod q) :
      (Fin n → ZMod p) ≃ {x : Fin n → ZMod (p ^ k) // ∀ i, π (x i) = y i} :=
    { toFun := fun u ↦ ⟨fun i ↦ x₀ y i + δ (u i), fun i ↦ by rw [map_add, hπ_x₀, hπ_δ, add_zero]⟩
      invFun := fun x i ↦ (((x.1 i - x₀ y i).val / q : ℕ) : ZMod p)
      left_inv := fun u ↦ funext fun i ↦ by
        dsimp only
        rw [add_sub_cancel_left]
        have hlt : q * (u i).val < p ^ k := by
          rw [← hqp]
          exact Nat.mul_lt_mul_of_pos_left (u i).val_lt (Nat.pos_of_ne_zero hq_ne)
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq_ne),
          ZMod.natCast_zmod_val]
      right_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only
        let d := x.1 i - x₀ y i
        have hπd : π d = 0 := by
          dsimp [d]
          rw [map_sub, x.2 i, hπ_x₀, sub_self]
        have hdvd : q ∣ d.val := (ZMod.natCast_eq_zero_iff d.val q).mp
          (by rw [← map_natCast π d.val, ZMod.natCast_zmod_val]; exact hπd)
        have hdiv_lt : d.val / q < p := Nat.div_lt_of_lt_mul (by rw [hqp]; exact d.val_lt)
        have hδ : δ ((d.val / q : ℕ) : ZMod p) = d := by
          dsimp [δ]
          rw [ZMod.val_natCast_of_lt hdiv_lt, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
        rw [hδ]
        exact add_sub_cancel (x₀ y i) (x.1 i) }
  rw [evalZeroCount_eq_card_filter, Finset.card_eq_sum_card_fiberwise
    (f := fun (x : Fin n → ZMod (p ^ k)) i ↦ π (x i))
    (t := (Finset.univ : Finset (Fin n → ZMod q))) fun _ _ ↦ Finset.mem_univ _]
  refine Finset.dvd_sum fun y _ ↦ ?_
  let fibSub : {x : Fin n → ZMod (p ^ k) // eval x f = 0 ∧ (fun i ↦ π (x i)) = y} ≃
      {u : Fin n → ZMod p // eval (fun i ↦ x₀ y i + δ (u i)) f = 0} :=
    ⟨fun x ↦ ⟨(fiberEquiv y).symm ⟨x.1, fun i ↦ congrFun x.2.2 i⟩, by
        have hx := congrArg Subtype.val
          ((fiberEquiv y).apply_symm_apply ⟨x.1, fun i ↦ congrFun x.2.2 i⟩)
        change eval ((fiberEquiv y) _).1 f = 0
        rw [hx]
        exact x.2.1⟩,
     fun u ↦ ⟨(fiberEquiv y u.1).1, u.2, funext (fiberEquiv y u.1).2⟩,
     fun x ↦ Subtype.ext (show ((fiberEquiv y) ((fiberEquiv y).symm ⟨x.1, _⟩)).1 = x.1 from
       congrArg Subtype.val ((fiberEquiv y).apply_symm_apply ⟨x.1, fun i ↦ congrFun x.2.2 i⟩)),
     fun u ↦ Subtype.ext ((fiberEquiv y).symm_apply_apply u.1)⟩
  rw [show ((Finset.univ.filter fun x : Fin n → ZMod (p ^ k) ↦ eval x f = 0).filter
      fun x ↦ (fun i ↦ π (x i)) = y).card =
      Nat.card {u : Fin n → ZMod p // eval (fun i ↦ x₀ y i + δ (u i)) f = 0} by
      rw [← Nat.card_congr fibSub, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.filter_filter]]
  have heval (u : Fin n → ZMod p) : eval (fun i ↦ x₀ y i + δ (u i)) f = eval (x₀ y) f +
      (q : ZMod (p ^ k)) * ∑ i : Fin n, eval (x₀ y) (pderiv i f) * ((u i).val : ZMod (p ^ k)) := by
    simpa [δ, Nat.cast_mul, mul_assoc] using
      eval_add_mul_of_sq_eq_zero hq_sq_zero (x₀ y) (fun i ↦ ((u i).val : ZMod (p ^ k))) f
  let c₀ : ZMod (p ^ k) := eval (x₀ y) f
  let g : Fin n → ZMod (p ^ k) := fun i ↦ eval (x₀ y) (pderiv i f)
  by_cases hc₀ : π c₀ = 0
  · have hdvd₀ : q ∣ c₀.val := (ZMod.natCast_eq_zero_iff c₀.val q).mp
      (by rw [← map_natCast π c₀.val, ZMod.natCast_zmod_val]; exact hc₀)
    let r₀ : ℕ := c₀.val / q
    have hc₀_eq : c₀ = (q : ZMod (p ^ k)) * (r₀ : ZMod (p ^ k)) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd₀, ZMod.natCast_zmod_val]
    have hiff (u : Fin n → ZMod p) : eval (fun i ↦ x₀ y i + δ (u i)) f = 0 ↔
        ∑ i : Fin n, ((g i).val : ZMod p) * u i = -(r₀ : ZMod p) := by
      rw [heval u]
      change c₀ + (q : ZMod (p ^ k)) * ∑ i : Fin n, g i * ((u i).val : ZMod (p ^ k)) = 0 ↔ _
      have hcast_sum : c₀ + (q : ZMod (p ^ k)) * ∑ i : Fin n, g i * ((u i).val : ZMod (p ^ k)) =
          ((q * (r₀ + ∑ i : Fin n, (g i).val * (u i).val) : ℕ) : ZMod (p ^ k)) := by
        rw [hc₀_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_sum, mul_add]
        congr 2
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [hcast_sum, ZMod.natCast_eq_zero_iff,
        dvd_prime_pow_mul_iff p k (r₀ + ∑ i : Fin n, (g i).val * (u i).val) (by omega) hp.pos,
        ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sum,
        show ∑ i : Fin n, (((g i).val * (u i).val : ℕ) : ZMod p) =
          ∑ i : Fin n, ((g i).val : ZMod p) * u i from
          Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_mul, ZMod.natCast_zmod_val],
        add_comm, add_eq_zero_iff_eq_neg]
    let subEqv : {u : Fin n → ZMod p // eval (fun i ↦ x₀ y i + δ (u i)) f = 0} ≃
        {u : Fin n → ZMod p // ∑ i : Fin n, ((g i).val : ZMod p) * u i = -(r₀ : ZMod p)} :=
      Equiv.subtypeEquiv (Equiv.refl _) fun u ↦ hiff u
    rw [Nat.card_congr subEqv]
    simpa [ZMod.card] using
      card_hyperplane_dvd_field hn (fun i ↦ ((g i).val : ZMod p)) (-(r₀ : ZMod p))
  · have hno : IsEmpty {u : Fin n → ZMod p // eval (fun i ↦ x₀ y i + δ (u i)) f = 0} :=
      ⟨fun u ↦ hc₀ (by
        have h0 := congrArg π u.2
        have hπq : π (q : ZMod (p ^ k)) = 0 := by rw [map_natCast, ZMod.natCast_self]
        rwa [heval u.1, map_add, map_mul, hπq, zero_mul, add_zero, map_zero] at h0)⟩
    rw [Nat.card_of_isEmpty]
    exact dvd_zero _

/-- Compiling counterexample at `k = 1`: for `m = 2 = 2 ^ 1`, `n = 2`, `d = 1`,
`P(evalZeroCount f.1 = 3) ≠ 0` (witnessed by `X 0 * X 1`) while `¬ (2 ^ (2 - 1) ∣ 3)`. -/
theorem observation_prime_power_k_one_disproof :
    (uniformOn (Set.univ : Set (restrictDegree (Fin 2) (ZMod (2 ^ 1)) 1))).real
        {f | evalZeroCount f.1 = 3} ≠ 0 ∧ ¬ (2 ^ (2 - 1) ∣ 3) := by
  let f₀ : MvPolynomial (Fin 2) (ZMod (2 ^ 1)) := X 0 * X 1
  have hf₀_mem : f₀ ∈ restrictDegree (Fin 2) (ZMod (2 ^ 1)) 1 := by
    rw [mem_restrictDegree]
    intro s hs i
    rw [show f₀ = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
      simp [f₀, X, monomial_mul_monomial]] at hs
    obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hs)
    rcases i with ⟨_ | _ | _, _⟩ <;> simp
  have hf₀_count : evalZeroCount f₀ = 3 := by
    rw [evalZeroCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun x : Fin 2 → ZMod (2 ^ 1) ↦ eval x f₀ = 0) =
        Finset.univ.erase (fun _ ↦ 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true,
        f₀, map_mul, eval_X]
      have hz2 (a : ZMod (2 ^ 1)) : a = 0 ∨ a = 1 := by
        have hv : a.val < 2 := ZMod.val_lt a
        rcases (by omega : a.val = 0 ∨ a.val = 1) with h0 | h1
        · left; rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero]
        · right; rw [← ZMod.natCast_zmod_val a, h1, Nat.cast_one]
      refine ⟨fun hmul h1 ↦ by simp [h1] at hmul, fun hne ↦ ?_⟩
      rcases hz2 (x 0) with h0 | h0
      · simp [h0]
      · rcases hz2 (x 1) with h1 | h1
        · simp [h1]
        · exfalso; apply hne; ext i; rcases i with ⟨_ | _ | k, hk⟩ <;> simp_all; omega
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
    norm_num
  have hpos_num : 0 < Nat.card {f : restrictDegree (Fin 2) (ZMod (2 ^ 1)) 1 //
      f ∈ {g | evalZeroCount g.1 = 3}} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨f₀, hf₀_mem⟩, hf₀_count⟩, inferInstance⟩
  refine ⟨?_, by decide⟩
  rw [uniformOn_univ_real]
  exact (div_pos (Nat.cast_pos.mpr hpos_num) (Nat.cast_pos.mpr Nat.card_pos)).ne'

/-- Zero probability outside multiples of `p ^ (n - 1)`: for prime `p`, `2 ≤ k`, `1 ≤ n`, and
any `d β : ℕ`, if `¬ (p ^ (n - 1) ∣ β)` then `P(evalZeroCount f = β) = 0`. -/
theorem probReal_evalZeroCount_zmod_pow_eq_zero_of_not_dvd {n p k d β : ℕ} (hp : p.Prime)
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hndvd : ¬ p ^ (n - 1) ∣ β) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod (p ^ k)) d))).real
        {f | evalZeroCount f.1 = β} = 0 := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hempty : {f : restrictDegree (Fin n) (ZMod (p ^ k)) d | evalZeroCount f.1 = β} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hβ ↦ hndvd (hβ ▸ dvd_evalZeroCount_zmod_prime_pow hp hk hn f.1)
  rw [hempty, measureReal_empty]

/-- Divisibility of positive-probability modular zero counts: for prime `p`, `2 ≤ k`, `1 ≤ n`, and
any `d β : ℕ`, if `P(evalZeroCount f = β) ≠ 0` then `p ^ (n - 1) ∣ β`. -/
theorem probReal_evalZeroCount_zmod_pow_ne_zero_imp_dvd {n p k d β : ℕ} (hp : p.Prime)
    (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hpos : (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod (p ^ k)) d))).real
        {f | evalZeroCount f.1 = β} ≠ 0) :
    p ^ (n - 1) ∣ β := by
  by_contra hndvd
  exact hpos (probReal_evalZeroCount_zmod_pow_eq_zero_of_not_dvd hp hk hn hndvd)

/-! ### 4. Joint intended-domain non-vacuity witness (`ZMod 4`, `ZMod 9`) -/

private lemma variance_evalZeroCount_zmod_of_eq {m p k d : ℕ} (hm : m = p ^ k) (hp : p.Prime)
    (hd : 1 ≤ d) :
    Var[fun f : restrictDegree (Fin 1) (ZMod m) d ↦ (evalZeroCount f.1 : ℝ);
        uniformOn Set.univ] = (k : ℝ) * (1 - 1 / (p : ℝ)) := by
  subst hm
  exact variance_evalZeroCount_restrictDegree_zmod_prime_pow p k d hp hd

private lemma probReal_evalZeroCount_zmod_eq_zero_of_eq {n m p k d β : ℕ} (hm : m = p ^ k)
    (hp : p.Prime) (hk : 2 ≤ k) (hn : 1 ≤ n) (hndvd : ¬ p ^ (n - 1) ∣ β) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod m) d))).real
        {f | evalZeroCount f.1 = β} = 0 := by
  subst hm
  exact probReal_evalZeroCount_zmod_pow_eq_zero_of_not_dvd hp hk hn hndvd

/-- Joint intended-domain non-vacuity witness for `n = 2` and `d = 2` on the prime-power rings
`ZMod 4` and `ZMod 9`, checking expected zero counts, univariate variances, and zero probabilities
for non-multiples of `p ^ (n - 1)`. -/
theorem primePowerZeros_witness :
    (uniformOn (Set.univ : Set (restrictDegree (Fin 2) (ZMod 4) 2)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] = (4 : ℝ) ∧
      Var[fun f : restrictDegree (Fin 1) (ZMod 4) 2 ↦
        (evalZeroCount f.1 : ℝ); uniformOn Set.univ] = (1 : ℝ) ∧
      (uniformOn (Set.univ : Set (restrictDegree (Fin 2) (ZMod 4) 2))).real
        {f | evalZeroCount f.1 = 3} = 0 ∧
      (uniformOn (Set.univ : Set (restrictDegree (Fin 2) (ZMod 9) 2)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] = (9 : ℝ) ∧
      Var[fun f : restrictDegree (Fin 1) (ZMod 9) 2 ↦
        (evalZeroCount f.1 : ℝ); uniformOn Set.univ] = (4 / 3 : ℝ) ∧
      (uniformOn (Set.univ : Set (restrictDegree (Fin 2) (ZMod 9) 2))).real
        {f | evalZeroCount f.1 = 5} = 0 :=
  ⟨(expectation_evalZeroCount_zmod_of_pos (n := 2) (m := 4) (d := 2) (by decide)
      (by decide)).trans (by norm_num),
    (variance_evalZeroCount_zmod_of_eq (by norm_num : 4 = 2 ^ 2) Nat.prime_two
      (by decide)).trans (by norm_num),
    probReal_evalZeroCount_zmod_eq_zero_of_eq (by norm_num : 4 = 2 ^ 2) Nat.prime_two
      (k := 2) (n := 2) (d := 2) (β := 3) le_rfl (by decide) (by decide),
    (expectation_evalZeroCount_zmod_of_pos (n := 2) (m := 9) (d := 2) (by decide)
      (by decide)).trans (by norm_num),
    (variance_evalZeroCount_zmod_of_eq (by norm_num : 9 = 3 ^ 2) Nat.prime_three
      (by decide)).trans (by norm_num),
    probReal_evalZeroCount_zmod_eq_zero_of_eq (by norm_num : 9 = 3 ^ 2) Nat.prime_three
      (k := 2) (n := 2) (d := 2) (β := 5) le_rfl (by decide) (by decide)⟩

end Papers.arxiv_2308_14580
