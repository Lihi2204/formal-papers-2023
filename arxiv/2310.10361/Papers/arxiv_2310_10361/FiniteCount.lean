module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Dragos Ghioca, Zinovy
   Reichstein, "Linear system of hypersurfaces passing through a Galois orbit",
   arXiv:2310.10361v8, https://arxiv.org/abs/2310.10361v8, DOI:
   https://doi.org/10.1007/s40993-024-00573-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import Papers.arxiv_2310_10361.FiniteProportion

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CafureMatera
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.SchwartzZippel
import PaperLib.AlgebraicGeometry.LinearSystem.Basic
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Projective Point Counts and Non-Exceptional Finite-Field Main Theorem (`arXiv:2310.10361`, §6)

Formalization of the non-exceptional finite-field counting argument in Section 6
(`\label{sect.finite}`) of Shamil Asgarli, Dragos Ghioca, and Zinovy Reichstein, *Linear system
of hypersurfaces passing through a Galois orbit* (`arXiv:2310.10361`,
`hypersurfaces-v8.tex`, lines 655–736):

1. **Projective point-count upper bounds**: deducing the projective Cafure–Matera bound
   `natCard_projectiveZeroSet_le_cafureMatera` (from the affine cone bound with factor
   $Q / (Q - 1)$ for $Q = |E|$) and the projective Schwartz–Zippel bound
   `natCard_projectiveZeroSet_map_le`.
2. **Lower-order error bound (`\label{sect.finite}` Claim)**: proving both the strengthened
   $(Q / (Q - 1))$-scaled inequality (`finite_counting_claim_scaled`, accommodating the projective
   cone factor and projective Schwartz–Zippel lower-order sum) and the literal inequality of the
   paper (`finite_counting_claim`).
3. **Non-exceptional finite-field case of `\label{thm:main}`**: combining `FiniteProportion`
   (`\label{prop:q>d}` and `\label{prop:sharper-bounds}`), the projective point-count bounds, and
   `finite_counting_claim_scaled` to obtain a point $P \in \mathbb{P}^n(E)$ avoiding every nonzero
   degree-$d$ hypersurface defined over $F$ whenever $|F| \ge 3$ and $(n, |F|, d)$ is not one of
   the six exceptional triples.

## Main declarations

* `Papers.«arxiv-2310.10361».natCard_projectiveZeroSet_le_cafureMatera`
* `Papers.«arxiv-2310.10361».natCard_projectiveZeroSet_map_le`
* `Papers.«arxiv-2310.10361».finite_counting_claim_scaled`
* `Papers.«arxiv-2310.10361».finite_counting_claim`
* `Papers.«arxiv-2310.10361».thm_main_finite_non_exceptional`

## Source correspondence

`hypersurfaces-v8.tex` (Section 6, lines 655–736):
* Projective point-count upper bounds (`\eqref{e.C-M}`, `\eqref{e.serre}`, lines 296–303):
  `Papers.«arxiv-2310.10361».natCard_projectiveZeroSet_le_cafureMatera`,
  `Papers.«arxiv-2310.10361».natCard_projectiveZeroSet_map_le`.
* `\label{sect.finite}` Claim (lines 693–709):
  `Papers.«arxiv-2310.10361».finite_counting_claim`,
  `Papers.«arxiv-2310.10361».finite_counting_claim_scaled`.
* `\label{thm:main}` (finite-field non-exceptional case, lines 711–735):
  `Papers.«arxiv-2310.10361».thm_main_finite_non_exceptional`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2310_10361

open MvPolynomial

/-! ### 1. Projective Point-Count Bounds -/

section PointCountBounds

private theorem mul_geom_sum_nat_eq {q : ℕ} (hq : 0 < q) (m : ℕ) :
    (q - 1) * ∑ j ∈ Finset.range m, q ^ j = q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.sub_mul, one_mul, pow_succ']
    have hpow := Nat.one_le_pow k q hq
    have hmul := Nat.le_mul_of_pos_left (q ^ k) hq
    omega

private theorem natCard_sigma_eq_sum {α : Type*} {β : α → Type*} [Fintype α]
    (hβ : ∀ a, Finite (β a)) :
    Nat.card (Σ a, β a) = ∑ a : α, Nat.card (β a) := by
  have : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_eq_nat_card]

private theorem natCard_field_eq_pow_finrank {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Finite E] {m : ℕ} (hE : Module.finrank F E = m) :
    Nat.card E = Fintype.card F ^ m := by
  have : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), hE]

private theorem exists_projectivization_rep_mem_projectiveZeroSet {F E : Type*} [Field F]
    [Field E] [Algebra F E] {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) F}
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) {P : ℙ E (Fin (n + 1) → E)}
    (hP : P ∈ f.projectiveZeroSet E) :
    ∃ p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F d),
      P ∈ (p.rep : MvPolynomial (Fin (n + 1)) F).projectiveZeroSet E := by
  let fV : homogeneousSubmodule (Fin (n + 1)) F d := ⟨f, (mem_homogeneousSubmodule d f).mpr hf⟩
  have hfV0 : fV ≠ 0 := fun h ↦ hf0 (congrArg Subtype.val h)
  let p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F d) := Projectivization.mk F fV hfV0
  refine ⟨p, ?_⟩
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F fV hfV0
  have hrep : (p.rep : MvPolynomial (Fin (n + 1)) F) = C (c : F) * f := by
    simpa [fV, p, Units.smul_def, smul_eq_C_mul] using congrArg Subtype.val hc.symm
  rw [p.rep.2.mem_projectiveZeroSet_iff_aeval_rep, hrep, map_mul,
    (hf.mem_projectiveZeroSet_iff_aeval_rep P).mp hP, mul_zero]

/-- **Projective Cafure–Matera point-count bound:** for a homogeneous polynomial $f$ of degree $d$
over $F$ that is absolutely irreducible, $|V_{\mathbb{P}}(f)(E)|$ is bounded above by
$\sum_{j < n} Q^j + \frac{Q}{Q - 1}\bigl((d - 1)(d - 2) Q^{n - 3/2} + 5 d^{13/3} Q^{n - 2}\bigr)$
for $Q = |E|$. -/
theorem natCard_projectiveZeroSet_le_cafureMatera
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E] {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) F} (hf : f.IsHomogeneous d)
    (hfabs : f.IsAbsolutelyIrreducible) :
    (Nat.card (f.projectiveZeroSet E) : ℝ) ≤
      (∑ j ∈ Finset.range n, (Nat.card E : ℝ) ^ j) +
        ((Nat.card E : ℝ) / ((Nat.card E : ℝ) - 1)) *
          (((d : ℝ) - 1) * ((d : ℝ) - 2) * (Nat.card E : ℝ) ^ ((n : ℝ) - 3 / 2) +
            5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (Nat.card E : ℝ) ^ ((n : ℝ) - 2)) := by
  have : Fintype E := Fintype.ofFinite E
  let fE : MvPolynomial (Fin (n + 1)) E := f.map (algebraMap F E)
  have hfE_hom : fE.IsHomogeneous d := hf.map (algebraMap F E)
  have hfE_abs : fE.IsAbsolutelyIrreducible := hfabs.map
  have hfE_deg : fE.totalDegree = d := hfE_hom.totalDegree hfE_abs.ne_zero
  have hd_pos : 0 < d := hfE_deg ▸ hfE_abs.totalDegree_pos
  have hcone := hfE_hom.natCard_affineZero_eq E hd_pos
  have haff_eq : affineHypersurfaceCard E fE =
      Nat.card {v : Fin (n + 1) → E // MvPolynomial.aeval v fE = 0} := by
    rw [affineHypersurfaceCard_eq_natCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ by rw [aeval_eq_eval])
  have hcm := cafureMatera_bound hfE_abs
  rw [satisfiesCafureMateraBound_iff, Fintype.card_fin, Nat.add_sub_cancel, hfE_deg,
    ← Nat.card_eq_fintype_card, haff_eq, hcone, projectiveZeroSet_algebraMap E f] at hcm
  have hcm_upper := (abs_le.mp hcm).2
  have hQ1_nat : 1 ≤ Nat.card E := Finite.card_pos
  have hQ_gt : (1 : ℝ) < Nat.card E := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card E)
  have hQ_pos : (0 : ℝ) < Nat.card E := by linarith
  have hQm1_pos : (0 : ℝ) < (Nat.card E : ℝ) - 1 := by linarith
  have hgeom : (Nat.card E : ℝ) ^ n - 1 =
      (∑ j ∈ Finset.range n, (Nat.card E : ℝ) ^ j) * ((Nat.card E : ℝ) - 1) := by
    rw [geom_sum_mul]
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hQ1_nat, Nat.cast_one] at hcm_upper
  have hmul_le :
      ((Nat.card E : ℝ) - 1) * (Nat.card (f.projectiveZeroSet E) : ℝ) ≤
        ((Nat.card E : ℝ) - 1) * (∑ j ∈ Finset.range n, (Nat.card E : ℝ) ^ j) +
          cafureMateraError (Nat.card E) (n + 1) d := by linarith only [hcm_upper, hgeom]
  have hdiv_le : (Nat.card (f.projectiveZeroSet E) : ℝ) ≤
      (∑ j ∈ Finset.range n, (Nat.card E : ℝ) ^ j) +
        cafureMateraError (Nat.card E) (n + 1) d / ((Nat.card E : ℝ) - 1) := by
    rw [← le_div_iff₀' hQm1_pos] at hmul_le
    rwa [add_div, mul_div_cancel_left₀ _ hQm1_pos.ne'] at hmul_le
  have hr1 : (Nat.card E : ℝ) ^ (((n + 1 : ℕ) : ℝ) - 3 / 2) =
      (Nat.card E : ℝ) * (Nat.card E : ℝ) ^ ((n : ℝ) - 3 / 2) := by
    rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 - 3 / 2 = 1 + ((n : ℝ) - 3 / 2) by ring,
      Real.rpow_add hQ_pos, Real.rpow_one]
  have hr2 : (Nat.card E : ℝ) ^ (((n + 1 : ℕ) : ℝ) - 2) =
      (Nat.card E : ℝ) * (Nat.card E : ℝ) ^ ((n : ℝ) - 2) := by
    rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 - 2 = 1 + ((n : ℝ) - 2) by ring,
      Real.rpow_add hQ_pos, Real.rpow_one]
  have herr_eq : cafureMateraError (Nat.card E) (n + 1) d / ((Nat.card E : ℝ) - 1) =
      ((Nat.card E : ℝ) / ((Nat.card E : ℝ) - 1)) *
        (((d : ℝ) - 1) * ((d : ℝ) - 2) * (Nat.card E : ℝ) ^ ((n : ℝ) - 3 / 2) +
          5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (Nat.card E : ℝ) ^ ((n : ℝ) - 2)) := by
    rw [cafureMateraError_eq, hr1, hr2]; ring
  rwa [← herr_eq]

/-- **Projective Schwartz–Zippel bound after base change:** for any nonzero homogeneous polynomial
$f \in F[X_0, \dots, X_n]$ of degree $d$ and any finite extension $E / F$,
$|V_{\mathbb{P}}(f)(E)| \le d \sum_{j < n} |E|^j$. -/
theorem natCard_projectiveZeroSet_map_le
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E] {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) F} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    Nat.card (f.projectiveZeroSet E) ≤ d * ∑ j ∈ Finset.range n, Nat.card E ^ j := by
  have hfE_ne : f.map (algebraMap F E) ≠ 0 := fun h0 ↦
    hf0 (map_injective _ (algebraMap F E).injective (by simpa using h0))
  rw [← projectiveZeroSet_algebraMap E f]
  exact (hf.map (algebraMap F E)).natCard_projectiveZeroSet_le hfE_ne

end PointCountBounds

/-! ### 2. Lower-Order Error Claim -/

section FiniteCountingClaim

private theorem choose_two_add_le_choose_add {n d : ℕ} (hn : 2 ≤ n) :
    (2 + d).choose 2 ≤ (n + d).choose n := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [show n + 1 + d = (n + d) + 1 by omega, Nat.choose_succ_succ]
    exact ih.trans (Nat.le_add_right _ _)

private theorem add_two_mul_add_one_div_two_eq_choose (d : ℕ) :
    (2 + d).choose 2 = (d + 2) * (d + 1) / 2 := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (d + 2) 2
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two,
    show d + 2 - 1 = d + 1 by omega] at hdesc
  rw [Nat.add_comm 2 d, mul_comm (d + 2) (d + 1), hdesc, Nat.mul_div_right _ (by decide : 0 < 2)]

private theorem linear_choose_bounds {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    2 * d + 4 ≤ (n + d).choose n ∧ 3 * d + 1 ≤ (n + d).choose n := by
  have hd_r : (3 : ℤ) ≤ d := by exact_mod_cast hd
  have h1 : (2 * d + 4) * 2 ≤ (d + 2) * (d + 1) := by
    zify
    have : (0 : ℤ) ≤ ((d : ℤ) - 3) * ((d : ℤ) + 2) := by nlinarith
    linarith
  have h2 : (3 * d + 1) * 2 ≤ (d + 2) * (d + 1) := by
    zify
    have : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) - 3) := by nlinarith
    linarith
  have hc1 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h1
  have hc2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h2
  rw [← add_two_mul_add_one_div_two_eq_choose] at hc1 hc2
  exact ⟨hc1.trans (choose_two_add_le_choose_add hn), hc2.trans (choose_two_add_le_choose_add hn)⟩

private theorem six_mul_sub_one_mul_sub_two_le_pow_three {d : ℕ} (hd : 3 ≤ d) :
    6 * (d - 1) * (d - 2) ≤ 3 ^ (d + 1) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hstep : 6 * (d + 1 - 1) * (d + 1 - 2) = 6 * d * (d - 1) := by congr 1
    have hd_r : (3 : ℤ) ≤ d := by exact_mod_cast hd
    have h1 : 6 * d * (d - 1) ≤ 3 * (6 * (d - 1) * (d - 2)) := by
      zify [show 1 ≤ d by omega, show 2 ≤ d by omega]
      have : (0 : ℤ) ≤ ((d : ℤ) - 1) * (2 * (d : ℤ) - 6) := by nlinarith
      linarith
    calc
      6 * (d + 1 - 1) * (d + 1 - 2) = 6 * d * (d - 1) := hstep
      _ ≤ 3 * (6 * (d - 1) * (d - 2)) := h1
      _ ≤ 3 * 3 ^ (d + 1) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (d + 1 + 1) := by rw [pow_succ, pow_succ]; ring

private theorem thirty_mul_pow_five_le_pow_three {d : ℕ} (hd : 3 ≤ d) :
    30 * d ^ 5 ≤ 3 ^ (3 * d) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hpow : (d + 1) ^ 5 ≤ 27 * d ^ 5 := by
      have h5 : (3 * (d + 1)) ^ 5 ≤ (4 * d) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      rw [mul_pow, mul_pow] at h5; norm_num at h5; omega
    calc
      30 * (d + 1) ^ 5 ≤ 30 * (27 * d ^ 5) := Nat.mul_le_mul_left 30 hpow
      _ = 27 * (30 * d ^ 5) := by ring
      _ ≤ 27 * 3 ^ (3 * d) := Nat.mul_le_mul_left 27 ih
      _ = 3 ^ (3 * (d + 1)) := by rw [Nat.mul_add, mul_one, pow_add]; ring

private theorem rpow_le_three_pow_neg {q k : ℕ} {x : ℝ} (hq : 3 ≤ q) (hx : x ≤ -(k : ℝ)) :
    (q : ℝ) ^ x ≤ (3 : ℝ) ^ (-(k : ℝ)) := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by linarith
  calc (q : ℝ) ^ x ≤ (q : ℝ) ^ (-(k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq1 hx
    _ = ((q : ℝ) ^ k)⁻¹ := by rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
    _ ≤ ((3 : ℝ) ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hq3 _)
    _ = (3 : ℝ) ^ (-(k : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

/-- **Scaled lower-order error bound:** for all $n \ge 2$, $q \ge 3$, $d \ge 3$, and
$m = \binom{n + d}{n}$, with $Q = q^m$,
$\frac{Q}{Q - 1} \bigl((d - 1)(d - 2) q^{m(n - 3/2)} + 5 d^{13/3} q^{m(n - 2)}\bigr)
  + 2 \sum_{j < n - 1} q^{mj} < q^{m(n - 1) - 1}$. -/
theorem finite_counting_claim_scaled {n q d : ℕ} (hn : 2 ≤ n) (hq : 3 ≤ q) (hd : 3 ≤ d) :
    let m : ℕ := (n + d).choose n
    let Q : ℝ := (q : ℝ) ^ m
    (Q / (Q - 1)) *
        (((d : ℝ) - 1) * ((d : ℝ) - 2) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 3 / 2)) +
          5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 2))) +
        2 * ∑ j ∈ Finset.range (n - 1), (q : ℝ) ^ (m * j) <
      (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 1) - 1) := by
  intro m Q
  obtain ⟨hm_ge1, hm_ge2⟩ := linear_choose_bounds hn hd
  have hm_ge10 : 10 ≤ m := by omega
  have hq_pos : (0 : ℝ) < q := by positivity
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let B : ℝ := (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 1) - 1)
  have hB_pos : 0 < B := by positivity
  have hQ_ge : 59049 ≤ q ^ m := by
    calc 59049 = 3 ^ 10 := by norm_num
      _ ≤ q ^ 10 := Nat.pow_le_pow_left hq 10
      _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm_ge10
  have hQ_real : (59049 : ℝ) ≤ Q := by
    simpa [Q] using (by exact_mod_cast hQ_ge : ((59049 : ℕ) : ℝ) ≤ ((q ^ m : ℕ) : ℝ))
  have hQ_sub_pos : (0 : ℝ) < Q - 1 := by linarith only [hQ_real]
  have hQQ_le : Q / (Q - 1) ≤ 2 := (div_le_iff₀ hQ_sub_pos).mpr (by linarith only [hQ_real])
  have hpow_fac1 : (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 3 / 2)) = B * (q : ℝ) ^ (1 - (m : ℝ) / 2) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  have hpow_fac2 : (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 2)) = B * (q : ℝ) ^ (1 - (m : ℝ)) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  have hterm1 : 2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) * (q : ℝ) ^ (1 - (m : ℝ) / 2)) ≤ 1 / 3 := by
    have hexp : 1 - (m : ℝ) / 2 ≤ -((d + 1 : ℕ) : ℝ) := by
      have : 2 * (d : ℝ) + 4 ≤ m := by exact_mod_cast hm_ge1
      rw [Nat.cast_add, Nat.cast_one]; linarith only [this]
    have hpow_q := rpow_le_three_pow_neg hq hexp
    have hd12 : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) := by nlinarith only [hd3]
    have hnat : ((6 * (d - 1) * (d - 2) : ℕ) : ℝ) ≤ ((3 ^ (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast six_mul_sub_one_mul_sub_two_le_pow_three hd
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 2 ≤ d)] at hnat
    push_cast at hnat
    have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ (d + 1) := by positivity
    calc 2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) * (q : ℝ) ^ (1 - (m : ℝ) / 2))
        ≤ 2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) * (3 : ℝ) ^ (-((d + 1 : ℕ) : ℝ))) := by gcongr
      _ = (6 * ((d : ℝ) - 1) * ((d : ℝ) - 2)) / (3 * (3 : ℝ) ^ (d + 1)) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, div_eq_mul_inv]; ring
      _ ≤ ((3 : ℝ) ^ (d + 1)) / (3 * (3 : ℝ) ^ (d + 1)) := by gcongr
      _ = 1 / 3 := by field_simp [h3pow_pos.ne']
  have hterm2 : 2 * (5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ (1 - (m : ℝ))) ≤ 1 / 3 := by
    have hexp : 1 - (m : ℝ) ≤ -((3 * d : ℕ) : ℝ) := by
      have : 3 * (d : ℝ) + 1 ≤ m := by exact_mod_cast hm_ge2
      push_cast; linarith only [this]
    have hpow_q := rpow_le_three_pow_neg hq hexp
    have hd13 : (d : ℝ) ^ ((13 : ℝ) / 3) ≤ (d : ℝ) ^ 5 :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hd3]) (by norm_num)).trans_eq
        (Real.rpow_natCast _ 5)
    have hnat : ((30 * d ^ 5 : ℕ) : ℝ) ≤ ((3 ^ (3 * d) : ℕ) : ℝ) := by
      exact_mod_cast thirty_mul_pow_five_le_pow_three hd
    push_cast at hnat
    have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ (3 * d) := by positivity
    calc 2 * (5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ (1 - (m : ℝ)))
        ≤ 2 * (5 * (d : ℝ) ^ 5 * (3 : ℝ) ^ (-((3 * d : ℕ) : ℝ))) := by gcongr
      _ = (30 * (d : ℝ) ^ 5) / (3 * (3 : ℝ) ^ (3 * d)) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, div_eq_mul_inv]; ring
      _ ≤ (3 : ℝ) ^ (3 * d) / (3 * (3 : ℝ) ^ (3 * d)) := by gcongr
      _ = 1 / 3 := by field_simp [h3pow_pos.ne']
  have hterm3 : 2 * ∑ j ∈ Finset.range (n - 1), (q : ℝ) ^ (m * j) < (1 / 1000 : ℝ) * B := by
    have hsum_nat := mul_geom_sum_nat_eq (pow_pos (by omega : 0 < q) m) (n - 1)
    have hsum_eq : ∑ j ∈ Finset.range (n - 1), (q : ℝ) ^ (m * j) =
        ((q : ℝ) ^ (m * (n - 1)) - 1) / (Q - 1) := by
      have hcast : (((q ^ m - 1 : ℕ) * ∑ j ∈ Finset.range (n - 1), (q ^ m) ^ j : ℕ) : ℝ) =
            (((q ^ m) ^ (n - 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hsum_nat
      push_cast [Nat.cast_sub (Nat.one_le_pow m q (by omega)),
        Nat.cast_sub (Nat.one_le_pow (n - 1) (q ^ m) (by omega))] at hcast
      simp_rw [pow_mul]; rw [eq_div_iff hQ_sub_pos.ne', mul_comm]; exact hcast
    have hB_mul : B * (q : ℝ) = (q : ℝ) ^ (m * (n - 1)) := by
      rw [show B * (q : ℝ) = (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 1) - 1) * (q : ℝ) ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add hq_pos]
      have hexp : (m : ℝ) * ((n : ℝ) - 1) - 1 + 1 = ((m * (n - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      rw [hexp, Real.rpow_natCast]
    have h2000 : (2000 : ℝ) * q < Q - 1 := by
      have h3_9 : 19683 ≤ q ^ (m - 1) := by
        calc 19683 = 3 ^ 9 := by norm_num
          _ ≤ q ^ 9 := Nat.pow_le_pow_left hq 9
          _ ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul_q : 19683 * q ≤ q ^ m := by
        calc 19683 * q ≤ q ^ (m - 1) * q := Nat.mul_le_mul_right q h3_9
          _ = q ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      have hcast : ((2000 * q + 1 : ℕ) : ℝ) < (q ^ m : ℕ) := by
        exact_mod_cast (by omega : 2000 * q + 1 < q ^ m)
      push_cast at hcast; change (2000 : ℝ) * q + 1 < Q at hcast; linarith only [hcast]
    have hlt_num : ((q : ℝ) ^ (m * (n - 1)) - 1) < (q : ℝ) ^ (m * (n - 1)) := by linarith only
    calc 2 * ∑ j ∈ Finset.range (n - 1), (q : ℝ) ^ (m * j)
        = 2 * (((q : ℝ) ^ (m * (n - 1)) - 1) / (Q - 1)) := by rw [hsum_eq]
      _ < 2 * ((q : ℝ) ^ (m * (n - 1)) / (Q - 1)) := by gcongr
      _ = ((2 * (q : ℝ)) / (Q - 1)) * B := by rw [← hB_mul]; ring
      _ < (1 / 1000 : ℝ) * B := by
          refine mul_lt_mul_of_pos_right ?_ hB_pos
          rw [div_lt_div_iff₀ hQ_sub_pos (by norm_num : (0 : ℝ) < 1000)]; linarith only [h2000]
  have hcm_nonneg :
      0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 3 / 2)) +
        5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 2)) := by
    have : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) := by nlinarith only [hd3]
    positivity
  calc
    (Q / (Q - 1)) *
        (((d : ℝ) - 1) * ((d : ℝ) - 2) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 3 / 2)) +
          5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 2))) +
        2 * ∑ j ∈ Finset.range (n - 1), (q : ℝ) ^ (m * j)
        ≤ 2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 3 / 2)) +
              5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 2))) +
            2 * ∑ j ∈ Finset.range (n - 1), (q : ℝ) ^ (m * j) := by gcongr
    _ = B * (2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) * (q : ℝ) ^ (1 - (m : ℝ) / 2)) +
            2 * (5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ (1 - (m : ℝ)))) +
          2 * ∑ j ∈ Finset.range (n - 1), (q : ℝ) ^ (m * j) := by
          rw [hpow_fac1, hpow_fac2]; ring
    _ < B * ((1 / 3 : ℝ) + (1 / 3 : ℝ)) + (1 / 1000 : ℝ) * B := by
          have h12 :
              B * (2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) * (q : ℝ) ^ (1 - (m : ℝ) / 2)) +
                  2 * (5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ (1 - (m : ℝ)))) ≤
                B * ((1 / 3 : ℝ) + (1 / 3 : ℝ)) := by gcongr
          linarith only [h12, hterm3]
    _ < B := by linarith only [hB_pos]

/-- **Lower-order error bound (`\label{sect.finite}` Claim):** for all $n \ge 2$, $q \ge 3$,
$d \ge 3$, and $m = \binom{n + d}{n}$,
$(d - 1)(d - 2) q^{m(n - 3/2)} + \sum_{j < n - 1} q^{mj} + 5 d^{13/3} q^{m(n - 2)}
  < q^{m(n - 1) - 1}$. -/
theorem finite_counting_claim {n q d : ℕ} (hn : 2 ≤ n) (hq : 3 ≤ q) (hd : 3 ≤ d) :
    let m : ℕ := (n + d).choose n
    ((d : ℝ) - 1) * ((d : ℝ) - 2) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 3 / 2)) +
        (∑ j ∈ Finset.range (n - 1), (q : ℝ) ^ (m * j)) +
        5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 2)) <
      (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 1) - 1) := by
  intro m
  let Q : ℝ := (q : ℝ) ^ m
  have hm_pos : 1 ≤ m := Nat.choose_pos (Nat.le_add_right n d)
  have hQ_gt : (1 : ℝ) < Q := by
    have h1 : 3 ^ 1 ≤ q ^ 1 := Nat.pow_le_pow_left hq 1
    have h2 : q ^ 1 ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm_pos
    simpa [Q] using (by exact_mod_cast (by omega : 1 < q ^ m) : ((1 : ℕ) : ℝ) < ((q ^ m : ℕ) : ℝ))
  have hQQ_ge : 1 ≤ Q / (Q - 1) := (le_div_iff₀ (by linarith only [hQ_gt])).mpr (by linarith only)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hcm_nonneg :
      0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 3 / 2)) +
        5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 2)) := by
    have : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) := by nlinarith only [hd3]
    positivity
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (n - 1), (q : ℝ) ^ (m * j) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hscaled := finite_counting_claim_scaled hn hq hd
  dsimp only at hscaled
  calc ((d : ℝ) - 1) * ((d : ℝ) - 2) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 3 / 2)) +
        (∑ j ∈ Finset.range (n - 1), (q : ℝ) ^ (m * j)) +
        5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 2))
      = 1 * (((d : ℝ) - 1) * ((d : ℝ) - 2) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 3 / 2)) +
            5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 2))) +
          1 * ∑ j ∈ Finset.range (n - 1), (q : ℝ) ^ (m * j) := by ring
    _ ≤ (Q / (Q - 1)) * (((d : ℝ) - 1) * ((d : ℝ) - 2) *
          (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 3 / 2)) +
            5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 2))) +
          2 * ∑ j ∈ Finset.range (n - 1), (q : ℝ) ^ (m * j) := by gcongr; linarith only
    _ < (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 1) - 1) := hscaled

end FiniteCountingClaim

/-! ### 3. Non-Exceptional Finite-Field Main Theorem -/

section NonExceptionalFinite

private theorem exists_point_avoid_of_n_eq_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    (d : ℕ) :
    ∃ P : ℙ E (Fin 1 → E),
      ∀ f : MvPolynomial (Fin 1) F, f.IsHomogeneous d → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  let v₀ : Fin 1 → E := fun _ ↦ 1
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ one_ne_zero (congr_fun h0 0)
  refine ⟨Projectivization.mk E v₀ hv₀, fun f hf hf0 hmem ↦ ?_⟩
  have hsingle : f = C (f.coeff (Finsupp.single 0 d)) * X 0 ^ d := by
    ext s
    by_cases hs : s = Finsupp.single 0 d
    · subst hs; simp [C_mul_X_pow_eq_monomial]
    · have hs_ne : s.degree ≠ d := fun hdeg ↦ hs <| by
        rw [Finsupp.ext_iff]; intro i; rw [Fin.eq_zero i, Finsupp.single_eq_same]
        simpa [Finsupp.degree_eq_sum] using hdeg
      rw [hf.coeff_eq_zero hs_ne, C_mul_X_pow_eq_monomial, coeff_monomial,
        ite_eq_right (fun h ↦ (hs h.symm).elim)]
  have hc0 : f.coeff (Finsupp.single 0 d) ≠ 0 := fun h0 ↦
    hf0 (by rw [hsingle, h0, map_zero, zero_mul])
  have hev : aeval v₀ f = algebraMap F E (f.coeff (Finsupp.single 0 d)) := by
    conv_lhs => rw [hsingle]; simp [v₀]
  rw [(hf.mem_projectiveZeroSet_mk_iff hv₀).mp hmem] at hev
  exact (map_ne_zero (algebraMap F E)).mpr hc0 hev.symm

private theorem exists_point_avoid_of_n_eq_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {d : ℕ} (hE : Module.finrank F E = d + 1) :
    ∃ P : ℙ E (Fin 2 → E),
      ∀ f : MvPolynomial (Fin 2) F, f.IsHomogeneous d → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top F E
  have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hdeg_min : (minpoly F α).natDegree = d + 1 := by
    rw [← IntermediateField.adjoin.finrank hα_int, hα,
      LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv, hE]
  let v₀ : Fin 2 → E := ![α, 1]
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ one_ne_zero (α := E) (by simpa [v₀] using congr_fun h0 1)
  refine ⟨Projectivization.mk E v₀ hv₀, fun f hf hf0 hmem ↦ ?_⟩
  let p : Polynomial F := aeval ![Polynomial.X, 1] f
  have hp_deg : p.natDegree ≤ d := hf.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp
  have hp_hom : p.homogenize d = f := Polynomial.homogenize_eq_of_isHomogeneous hf rfl
  have hp_ne : p ≠ 0 := fun hp0 ↦ hf0 (by rw [← hp_hom, hp0, Polynomial.homogenize_zero])
  have hp_eval : Polynomial.aeval α p = 0 := by
    have hev : aeval v₀ f = 0 := (hf.mem_projectiveZeroSet_mk_iff hv₀).mp hmem
    rw [← hp_hom, Polynomial.aeval_homogenize_of_eq_one hp_deg v₀ rfl] at hev
    simpa [v₀] using hev
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd F α hp_eval) hp_ne
  omega

private theorem non_exceptional_branch_dichotomy {n q d : ℕ} (hn2 : 2 ≤ n) (hq : 3 ≤ q)
    (hdq : q ≤ d)
    (hnonexc : (n, q, d) ∉
      ({(2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 4, 4), (2, 4, 5), (2, 5, 5)} :
        Set (ℕ × ℕ × ℕ))) :
    (n = 2 ∧ 6 ≤ d ∧ 3 ≤ q) ∨ (3 ≤ n ∧ 3 ≤ d ∧ 3 ≤ q) := by
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · refine Or.inl ⟨rfl, ?_, hq⟩
    by_contra! hd6
    rcases (by omega : d = 3 ∨ d = 4 ∨ d = 5) with rfl | rfl | rfl <;>
      rcases (by omega : q = 3 ∨ q = 4 ∨ q = 5) with rfl | rfl | rfl <;> simp_all
  · exact Or.inr ⟨hn3, by omega, hq⟩

private theorem real_counting_contradiction {n q d m : ℕ} (hn2 : 2 ≤ n) (hq : 3 ≤ q) (hd3 : 3 ≤ d)
    (hm_eq : m = (n + d).choose n) {N t : ℝ} (hN_pos : 0 < N)
    (hN_eq : N = ((q : ℝ) ^ m - 1) / ((q : ℝ) - 1))
    (ht_nonneg : 0 ≤ t) (hsharp : ((d : ℝ) - 1) * t * (q : ℝ) ≤ 2) :
    let Q : ℝ := (q : ℝ) ^ m
    let A : ℝ := Q ^ (n - 1)
    let G : ℝ := ∑ j ∈ Finset.range (n - 1), Q ^ j
    let Ecm : ℝ := (Q / (Q - 1)) *
      (((d : ℝ) - 1) * ((d : ℝ) - 2) * Q ^ ((n : ℝ) - 3 / 2) +
        5 * (d : ℝ) ^ ((13 : ℝ) / 3) * Q ^ ((n : ℝ) - 2))
    (1 - t) * N * (A + G + Ecm) + t * N * ((d : ℝ) * A + (d : ℝ) * G) < (q : ℝ) ^ (m * n) := by
  intro Q A G Ecm
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hq3]
  have hdt : ((d : ℝ) - 1) * t ≤ 2 / (q : ℝ) := (le_div_iff₀ hq_pos).mpr hsharp
  have hdt_two : 1 + ((d : ℝ) - 1) * t ≤ 2 := by
    have : 2 / (q : ℝ) ≤ 2 / 3 := by gcongr
    linarith only [hdt, this]
  have hm_pos : 1 ≤ m := hm_eq ▸ Nat.choose_pos (Nat.le_add_right n d)
  have hQ_gt : (1 : ℝ) < Q := by
    have hnat : 1 < q ^ m := by
      have h1 : 3 ^ 1 ≤ q ^ 1 := Nat.pow_le_pow_left hq 1
      have h2 : q ^ 1 ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm_pos
      omega
    simpa [Q] using (by exact_mod_cast hnat : ((1 : ℕ) : ℝ) < ((q ^ m : ℕ) : ℝ))
  have hEcm_nonneg : 0 ≤ Ecm := by
    have h1 : 0 ≤ Q / (Q - 1) := div_nonneg (by positivity) (by linarith only [hQ_gt])
    have hd_r : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    have h2 : 0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) := by nlinarith only [hd_r]
    exact mul_nonneg h1 (by positivity)
  have hcomb_sum :
      (1 - t) * N * (A + G + Ecm) + t * N * ((d : ℝ) * A + (d : ℝ) * G) ≤
        N * ((1 + 2 / (q : ℝ)) * A + (Ecm + 2 * G)) := by
    have hG_nonneg : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hA_nonneg : 0 ≤ A := by positivity
    rw [show (1 - t) * N * (A + G + Ecm) + t * N * ((d : ℝ) * A + (d : ℝ) * G) =
        N * ((1 + ((d : ℝ) - 1) * t) * A + (1 + ((d : ℝ) - 1) * t) * G + (1 - t) * Ecm) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
    have h1 : (1 + ((d : ℝ) - 1) * t) * A ≤ (1 + 2 / (q : ℝ)) * A := by gcongr
    have h2 : (1 + ((d : ℝ) - 1) * t) * G ≤ 2 * G := by gcongr
    have h3 : (1 - t) * Ecm ≤ Ecm := by nlinarith only [ht_nonneg, hEcm_nonneg]
    linarith only [h1, h2, h3]
  have hclaim := finite_counting_claim_scaled hn2 hq hd3
  rw [← hm_eq] at hclaim; dsimp only at hclaim
  have hG_eq : G = ∑ j ∈ Finset.range (n - 1), (q : ℝ) ^ (m * j) := by
    dsimp only [G, Q]; simp_rw [← pow_mul]
  have hEcm_eq : Ecm = (Q / (Q - 1)) *
      (((d : ℝ) - 1) * ((d : ℝ) - 2) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 3 / 2)) +
        5 * (d : ℝ) ^ ((13 : ℝ) / 3) * (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 2))) := by
    dsimp only [Ecm, Q]
    rw [← Real.rpow_natCast (q : ℝ) m, ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le]
  have hclaim' : Ecm + 2 * G < (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 1) - 1) := by rwa [hEcm_eq, hG_eq]
  have hAq_eq : (q : ℝ) ^ ((m : ℝ) * ((n : ℝ) - 1) - 1) = A / (q : ℝ) := by
    dsimp only [A, Q]; rw [eq_div_iff hq_pos.ne']
    conv_lhs => rhs; rw [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hq_pos]
    have hexp : (m : ℝ) * ((n : ℝ) - 1) - 1 + 1 = ((m * (n - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    rw [hexp, Real.rpow_natCast, pow_mul]
  have hsplit : (1 + 2 / (q : ℝ)) * A + A / (q : ℝ) = A * ((q : ℝ) + 3) / (q : ℝ) := by
    field_simp [hq_pos.ne']; ring
  have hinner : (1 + 2 / (q : ℝ)) * A + (Ecm + 2 * G) < A * ((q : ℝ) + 3) / (q : ℝ) := by
    rw [hAq_eq] at hclaim'; linarith only [hclaim', hsplit]
  have hAqm : Q * A = (q : ℝ) ^ (m * n) := by
    dsimp only [A, Q]
    rw [← pow_mul, ← pow_add, show m + m * (n - 1) = m * n by
      calc m + m * (n - 1) = m * (1 + (n - 1)) := by ring
        _ = m * n := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ n)]]
  have hquad : (q : ℝ) + 3 ≤ (q : ℝ) ^ 2 - (q : ℝ) := by nlinarith only [hq3]
  have hsub_le : (Q - 1) * (A * ((q : ℝ) + 3)) ≤ Q * (A * ((q : ℝ) + 3)) :=
    mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
  have hmain_le : N * (A * ((q : ℝ) + 3) / (q : ℝ)) ≤ (q : ℝ) ^ (m * n) := by
    rw [hN_eq, div_mul_div_comm, div_le_iff₀ (mul_pos hq1_pos hq_pos)]
    calc (Q - 1) * (A * ((q : ℝ) + 3)) ≤ Q * (A * ((q : ℝ) + 3)) := hsub_le
      _ = (q : ℝ) ^ (m * n) * ((q : ℝ) + 3) := by rw [← hAqm]; ring
      _ ≤ (q : ℝ) ^ (m * n) * ((q : ℝ) ^ 2 - (q : ℝ)) := by gcongr
      _ = (q : ℝ) ^ (m * n) * (((q : ℝ) - 1) * (q : ℝ)) := by ring
  exact hcomb_sum.trans_lt ((mul_lt_mul_of_pos_left hinner hN_pos).trans_le hmain_le)

private theorem exists_point_avoid_two_le_non_exceptional
    {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E]
    {n q d : ℕ} (hF : Fintype.card F = q) (hq : 3 ≤ q)
    (hE : Module.finrank F E = (n + d).choose n)
    (hn2 : 2 ≤ n) (hd3 : 3 ≤ d)
    (hbranch : (n = 2 ∧ 6 ≤ d ∧ 3 ≤ q) ∨ (3 ≤ n ∧ 3 ≤ d ∧ 3 ≤ q)) :
    ∃ P : ℙ E (Fin (n + 1) → E),
      ∀ f : MvPolynomial (Fin (n + 1)) F, f.IsHomogeneous d → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  classical
  by_contra! hcov
  let m : ℕ := (n + d).choose n
  let V := homogeneousSubmodule (Fin (n + 1)) F d
  have hFiniteV : Finite ↥V := Module.finite_of_finite F
  have hFintypePV : Fintype (ℙ F V) := Fintype.ofFinite (ℙ F V)
  have hcardE : Nat.card E = q ^ m := hF ▸ natCard_field_eq_pow_finrank hE
  let Q : ℝ := (q : ℝ) ^ m
  have hQE : (Nat.card E : ℝ) = Q := by
    simpa [Q] using (by exact_mod_cast hcardE : ((Nat.card E : ℕ) : ℝ) = ((q ^ m : ℕ) : ℝ))
  have hsurj : ∀ P : ℙ E (Fin (n + 1) → E),
      ∃ x : (Σ p : ℙ F V, (p.rep : MvPolynomial (Fin (n + 1)) F).projectiveZeroSet E),
        x.2.1 = P := fun P ↦ by
    obtain ⟨f, hf_hom, hf0, hf_mem⟩ := hcov P
    obtain ⟨p, hp_mem⟩ := exists_projectivization_rep_mem_projectiveZeroSet hf_hom hf0 hf_mem
    exact ⟨⟨p, ⟨P, hp_mem⟩⟩, rfl⟩
  have hcard_le : Nat.card (ℙ E (Fin (n + 1) → E)) ≤
      ∑ p : ℙ F V, Nat.card ((p.rep : MvPolynomial (Fin (n + 1)) F).projectiveZeroSet E) :=
    (Nat.card_le_card_of_injective (fun P ↦ Classical.choose (hsurj P)) fun P₁ P₂ hEq ↦
      (Classical.choose_spec (hsurj P₁)).symm.trans ((congrArg (fun x ↦ x.2.1) hEq).trans
        (Classical.choose_spec (hsurj P₂)))).trans_eq (natCard_sigma_eq_sum fun _ ↦ inferInstance)
  let P_irr : ℙ F V → Prop := fun p ↦ (p.rep : MvPolynomial (Fin (n + 1)) F).IsAbsolutelyIrreducible
  let S_irr := Finset.univ.filter P_irr
  let S_red := Finset.univ.filter (fun p ↦ ¬ P_irr p)
  have hsplit_sum :
      (∑ p : ℙ F V, (Nat.card ((p.rep : MvPolynomial (Fin (n + 1)) F).projectiveZeroSet E) : ℝ)) =
        (∑ p ∈ S_irr, (Nat.card ((p.rep : MvPolynomial (Fin (n + 1)) F).projectiveZeroSet E) : ℝ)) +
        ∑ p ∈ S_red,
          (Nat.card ((p.rep : MvPolynomial (Fin (n + 1)) F).projectiveZeroSet E) : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ P_irr _).symm
  let A : ℝ := Q ^ (n - 1)
  let G : ℝ := ∑ j ∈ Finset.range (n - 1), Q ^ j
  let Ecm : ℝ := (Q / (Q - 1)) * (((d : ℝ) - 1) * ((d : ℝ) - 2) * Q ^ ((n : ℝ) - 3 / 2) +
    5 * (d : ℝ) ^ ((13 : ℝ) / 3) * Q ^ ((n : ℝ) - 2))
  have hsum_range_n : ∑ j ∈ Finset.range n, Q ^ j = A + G := by
    rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ, add_comm]
  have hirr_bound : ∑ p ∈ S_irr,
        (Nat.card ((p.rep : MvPolynomial (Fin (n + 1)) F).projectiveZeroSet E) : ℝ) ≤
      (S_irr.card : ℝ) * (A + G + Ecm) :=
    (Finset.sum_le_card_nsmul _ _ (A + G + Ecm) fun p hp ↦ by
      have hcm := natCard_projectiveZeroSet_le_cafureMatera (E := E) p.rep.2
        (Finset.mem_filter.mp hp).2
      rwa [hQE, hsum_range_n] at hcm).trans_eq (nsmul_eq_mul _ _)
  have hred_bound : ∑ p ∈ S_red,
        (Nat.card ((p.rep : MvPolynomial (Fin (n + 1)) F).projectiveZeroSet E) : ℝ) ≤
      (S_red.card : ℝ) * ((d : ℝ) * A + (d : ℝ) * G) :=
    (Finset.sum_le_card_nsmul _ _ ((d : ℝ) * A + (d : ℝ) * G) fun p _ ↦ by
      have hp_ne : (p.rep : MvPolynomial (Fin (n + 1)) F) ≠ 0 := fun h0 ↦
        p.rep_ne_zero (Subtype.ext h0)
      have hsz : (Nat.card ((p.rep : MvPolynomial (Fin (n + 1)) F).projectiveZeroSet E) : ℝ) ≤
          ((d * ∑ j ∈ Finset.range n, Nat.card E ^ j : ℕ) : ℝ) := by
        exact_mod_cast natCard_projectiveZeroSet_map_le (E := E) p.rep.2 hp_ne
      push_cast [hQE] at hsz; rwa [hsum_range_n, mul_add] at hsz).trans_eq (nsmul_eq_mul _ _)
  let N : ℝ := (Nat.card (ℙ F V) : ℝ)
  let t : ℝ := geomReducibleFraction F n d
  have hN_pos : 0 < N := by
    have hN_nat : 0 < Nat.card (ℙ F V) := by
      rw [Projectivization.card_of_finrank F V (finrank_homogeneousSubmodule_fin_succ F n d)]
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨0, Finset.mem_range.mpr (Nat.choose_pos (Nat.le_add_right n d)), by simp⟩
    simpa [N] using (by exact_mod_cast hN_nat : ((0 : ℕ) : ℝ) < (Nat.card (ℙ F V) : ℝ))
  have hS_red_eq : (S_red.card : ℝ) = t * N := by
    have hcard_red : S_red.card = Nat.card {p : ℙ F V // ¬ P_irr p} := by
      rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ by simp [S_red, P_irr])
    rw [hcard_red]; dsimp only [t, N]
    rw [geomReducibleFraction_def, div_mul_cancel₀ _ hN_pos.ne']
  have hS_irr_eq : (S_irr.card : ℝ) = (1 - t) * N := by
    have hsum_card : S_irr.card + S_red.card = Nat.card (ℙ F V) := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_eq_nat_card]
    have hcast : ((S_irr.card + S_red.card : ℕ) : ℝ) = ((Nat.card (ℙ F V) : ℕ) : ℝ) := by
      exact_mod_cast hsum_card
    push_cast at hcast; change (S_irr.card : ℝ) + (S_red.card : ℝ) = N at hcast
    rw [hS_red_eq] at hcast; linarith only [hcast]
  have hN_eq : N = (Q - 1) / ((q : ℝ) - 1) := by
    have h1 : (q - 1) * Nat.card (ℙ F V) = q ^ m - 1 := by
      rw [← hF, Projectivization.card_of_finrank F V (finrank_homogeneousSubmodule_fin_succ F n d)]
      simp only [Nat.card_eq_fintype_card]; exact mul_geom_sum_nat_eq Fintype.card_pos m
    have hcast : (((q - 1 : ℕ) * Nat.card (ℙ F V) : ℕ) : ℝ) = (((q ^ m - 1 : ℕ) : ℝ)) := by
      exact_mod_cast h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (Nat.one_le_pow m q (by omega))]
      at hcast
    have hq_r : (3 : ℝ) ≤ q := by exact_mod_cast hq
    rw [eq_div_iff (by linarith only [hq_r] : (q : ℝ) - 1 ≠ 0), mul_comm]; exact hcast
  have hsharp : ((d : ℝ) - 1) * t * (q : ℝ) ≤ 2 := by
    have := prop_sharper_bounds (F := F) (hF ▸ hbranch); rwa [hF] at this
  have hlt := real_counting_contradiction hn2 hq hd3 rfl hN_pos hN_eq
    (geomReducibleFraction_nonneg F n d) hsharp
  dsimp only at hlt
  have hPE_ge : (q : ℝ) ^ (m * n) ≤ (Nat.card (ℙ E (Fin (n + 1) → E)) : ℝ) := by
    have hPE_card : Nat.card (ℙ E (Fin (n + 1) → E)) =
        ∑ j ∈ Finset.range (n + 1), (q ^ m) ^ j := by
      rw [Projectivization.card_of_finrank E _ (Module.finrank_fin_fun E), hcardE]
    exact_mod_cast (by
      rw [hPE_card, pow_mul]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self n)) :
      q ^ (m * n) ≤ Nat.card (ℙ E (Fin (n + 1) → E)))
  have hcard_real : (Nat.card (ℙ E (Fin (n + 1) → E)) : ℝ) ≤
      ∑ p : ℙ F V, (Nat.card ((p.rep : MvPolynomial (Fin (n + 1)) F).projectiveZeroSet E) : ℝ) := by
    exact_mod_cast hcard_le
  rw [hS_irr_eq] at hirr_bound; rw [hS_red_eq] at hred_bound
  linarith only [hcard_real, hsplit_sum, hirr_bound, hred_bound, hlt, hPE_ge]

/-- **Finite-field non-exceptional case of `\label{thm:main}`:** for any finite field $F$ of
cardinality $q \ge 3$, any field extension $E / F$ of degree $m = \binom{n + d}{n}$, and
$(n, q, d) \notin \{(2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 4, 4), (2, 4, 5), (2, 5, 5)\}$,
there exists $P \in \mathbb{P}^n(E)$ lying on no degree-$d$ hypersurface defined over $F$. -/
theorem thm_main_finite_non_exceptional
    {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E]
    {n q d : ℕ} (hF : Fintype.card F = q) (hq : 3 ≤ q)
    (hE : Module.finrank F E = (n + d).choose n)
    (hnonexc : (n, q, d) ∉
      ({(2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 4, 4), (2, 4, 5), (2, 5, 5)} :
        Set (ℕ × ℕ × ℕ))) :
    ∃ P : ℙ E (Fin (n + 1) → E),
      ∀ f : MvPolynomial (Fin (n + 1)) F, f.IsHomogeneous d → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  by_cases hdq : d < q
  · exact exists_point_not_mem_projectiveZeroSet_of_deg_lt_card hE (hF ▸ hdq)
  have hqd : q ≤ d := Nat.le_of_not_lt hdq
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn_eq : n = 0 := by omega
    subst hn_eq; exact exists_point_avoid_of_n_eq_zero d
  · rw [show (1 + d).choose 1 = d + 1 by rw [Nat.add_comm, Nat.choose_one_right]] at hE
    exact exists_point_avoid_of_n_eq_one hE
  · exact exists_point_avoid_two_le_non_exceptional hF hq hE hn2 (by omega)
      (non_exceptional_branch_dichotomy hn2 hq hqd hnonexc)

end NonExceptionalFinite

end Papers.arxiv_2310_10361
