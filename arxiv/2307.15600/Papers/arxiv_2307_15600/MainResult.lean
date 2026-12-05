module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2307_15600.LinearMinimax
public import Papers.arxiv_2307_15600.OptimalC

/-!
# Complete FRGR Constant Procedure, Joint Optimality, and Specializations

Formalizes Section 5 (Algorithm 3), the Section 6 leading-coefficient sign match, and the
concrete FRSR, reciprocal, reciprocal cube root, and $x^{-2/3}$ specializations of Mike Day,
*Generalising the Fast Reciprocal Square Root Algorithm* (`arXiv:2307.15600v1`).

Combining scale invariance and the leading-coefficient sign theorem from
`Papers.arxiv_2307_15600.ScaleInvariance` and the optimal fractional offset $t^*(a, b)$ from
`Papers.arxiv_2307_15600.OptimalC` with weighted Chebyshev equioscillation and the closed-form
linear minimax formulas from `Papers.arxiv_2307_15600.LinearMinimax`, this module defines the
complete constant-determination procedure `determineFRGRConstants`, proves its joint global
optimality and integer-shift uniqueness over all $(c', p') \in \mathbb{R} \times \mathcal{P}_n$
along with exact degree $n$ and leading-coefficient sign $(-1)^n$, and gives exact closed-form
specializations to FRSR ($a = 1, b = 2$), the reciprocal function ($a = b = 1$), the reciprocal
cube root ($a = 1, b = 3$), and $x^{-2/3}$ ($a = 2, b = 3$).

## Main declarations

- `Papers.arxiv_2307_15600.FRGRConstants`, `Papers.arxiv_2307_15600.determineFRGRConstants`,
  `Papers.arxiv_2307_15600.peakRelError`, `Papers.arxiv_2307_15600.peakRelError_eq_norm`,
  `Papers.arxiv_2307_15600.determineFRGRConstants_peakRelError`,
  `Papers.arxiv_2307_15600.determineFRGRConstants_optimal`,
  `Papers.arxiv_2307_15600.determineFRGRConstants_optimal_eq_iff`,
  `Papers.arxiv_2307_15600.weightedBestUniformApproximant_posRootWeight_degree_and_sign`,
  `Papers.arxiv_2307_15600.determineFRGRConstants_poly_degree_and_sign`: complete
  constant-determination procedure, global peak relative error on $(0, \infty)$, joint global
  optimality and uniqueness over $\mathbb{R} \times \mathcal{P}_n$, and exact degree $n$ with
  leading-coefficient sign $(-1)^n$.
- `Papers.arxiv_2307_15600.rBar_three`, `Papers.arxiv_2307_15600.tStar_frsr`,
  `Papers.arxiv_2307_15600.determineFRGRConstants_frsr_c`, `Papers.arxiv_2307_15600.zMin_frsr`,
  `Papers.arxiv_2307_15600.zMax_frsr`,
  `Papers.arxiv_2307_15600.determineFRGRConstants_frsr_poly`,
  `Papers.arxiv_2307_15600.peakRelError_frsr`: exact closed-form specialization to linear FRSR
  ($a = 1, b = 2, n = 1, s = -1$).
- `Papers.arxiv_2307_15600.rBar_two`, `Papers.arxiv_2307_15600.t1_two`,
  `Papers.arxiv_2307_15600.tStar_frcp`, `Papers.arxiv_2307_15600.determineFRGRConstants_frcp_c`,
  `Papers.arxiv_2307_15600.zMin_frcp`, `Papers.arxiv_2307_15600.zMax_frcp`,
  `Papers.arxiv_2307_15600.determineFRGRConstants_frcp_poly`,
  `Papers.arxiv_2307_15600.peakRelError_frcp`: exact closed-form specialization to the linear
  reciprocal approximation ($a = 1, b = 1, n = 1, s = -1$).
- `Papers.arxiv_2307_15600.rBar_four`, `Papers.arxiv_2307_15600.t1_four_lt_one_third`,
  `Papers.arxiv_2307_15600.tStar_frcr`, `Papers.arxiv_2307_15600.rho_frcr_lt_t1`,
  `Papers.arxiv_2307_15600.tStar_two_three`: exact specializations to the reciprocal cube root
  ($a = 1, b = 3$, including clamping $t_1(4)$ to $[1/3, 2/3]$) and $x^{-2/3}$ ($a = 2, b = 3$).

## Source correspondence

- Section 5 (`main_result.tex`, Algorithm `\ref{alg:FRGR-constants}`): `FRGRConstants`,
  `determineFRGRConstants`, `peakRelError`, `peakRelError_eq_norm`,
  `determineFRGRConstants_peakRelError`, `determineFRGRConstants_optimal`,
  `determineFRGRConstants_optimal_eq_iff`.
- Section 6 (`use_of_monics.tex`, line 13):
  `weightedBestUniformApproximant_posRootWeight_degree_and_sign`,
  `determineFRGRConstants_poly_degree_and_sign`.
- Section 7.2 (`linear_minimax.tex`, lines 38–40): `rBar_three`,
  `tStar_frsr`, `determineFRGRConstants_frsr_c`, `zMin_frsr`, `zMax_frsr`,
  `determineFRGRConstants_frsr_poly`, `peakRelError_frsr`.
- Section 7.3 (`linear_minimax.tex`, lines 52–54): `rBar_two`, `t1_two`, `tStar_frcp`,
  `determineFRGRConstants_frcp_c`, `zMin_frcp`, `zMax_frcp`,
  `determineFRGRConstants_frcp_poly`, `peakRelError_frcp`.
- Section 10.4 (`results.tex`, footnote 1 and line 155): `rBar_four`, `t1_four_lt_one_third`,
  `tStar_frcr`, `rho_frcr_lt_t1`, `tStar_two_three`.

## Formalization Notes

None.
-/

open scoped Polynomial

namespace Papers.arxiv_2307_15600

@[expose] public section

/-! ### Section 5: Complete FRGR Constant Procedure and Joint Global Optimality -/

/-- Bundle of constants produced by the complete FRGR constant-determination procedure:
the offset $c$, auxiliary bounds $z_{\min}$ and $z_{\max}$, and degree-$n$ minimax polynomial. -/
@[ext]
structure FRGRConstants where
  /-- The pseudolog offset constant $c = s + t^*$. -/
  c : ℝ
  /-- The minimum auxiliary value $z_{\min}(c)$. -/
  zMinVal : ℝ
  /-- The maximum auxiliary value $z_{\max}(c)$. -/
  zMaxVal : ℝ
  /-- The degree-$n$ relative-error minimax polynomial $p(z)$ on $[z_{\min}(c), z_{\max}(c)]$. -/
  poly : ℝ[X]

/-- Complete procedure determining optimal FRGR constants $(c, z_{\min}, z_{\max}, p)$ for
exponents $(a, b)$, polynomial degree $n$, and integer shift parameter $s \in \mathbb{Z}$. -/
noncomputable def determineFRGRConstants (a b n : ℕ) (s : ℤ) : FRGRConstants :=
  let c : ℝ := (s : ℝ) + tStar a b
  { c := c
    zMinVal := zMin a b c
    zMaxVal := zMax a b c
    poly := Polynomial.weightedBestUniformApproximant (zMin a b c) (zMax a b c) n
      (posRootWeight b (zMin_pos a b c)) (invRootMap b (zMin_pos a b c)) }

/-- Definitional unfolding of `determineFRGRConstants`. -/
theorem determineFRGRConstants_def (a b n : ℕ) (s : ℤ) :
    determineFRGRConstants a b n s =
      let c : ℝ := (s : ℝ) + tStar a b
      { c := c
        zMinVal := zMin a b c
        zMaxVal := zMax a b c
        poly := Polynomial.weightedBestUniformApproximant (zMin a b c) (zMax a b c) n
          (posRootWeight b (zMin_pos a b c)) (invRootMap b (zMin_pos a b c)) } := rfl

/-- The offset field of `determineFRGRConstants a b n s` is $s + t^*(a, b)$. -/
@[simp, grind =]
theorem determineFRGRConstants_c (a b n : ℕ) (s : ℤ) :
    (determineFRGRConstants a b n s).c = (s : ℝ) + tStar a b := rfl

/-- The `zMinVal` field of `determineFRGRConstants a b n s` is $z_{\min}(s + t^*)$. -/
@[simp, grind =]
theorem determineFRGRConstants_zMinVal (a b n : ℕ) (s : ℤ) :
    (determineFRGRConstants a b n s).zMinVal = zMin a b ((s : ℝ) + tStar a b) := rfl

/-- The `zMaxVal` field of `determineFRGRConstants a b n s` is $z_{\max}(s + t^*)$. -/
@[simp, grind =]
theorem determineFRGRConstants_zMaxVal (a b n : ℕ) (s : ℤ) :
    (determineFRGRConstants a b n s).zMaxVal = zMax a b ((s : ℝ) + tStar a b) := rfl

/-- The `poly` field of `determineFRGRConstants a b n s` is the weighted best uniform approximant
on $[z_{\min}(s + t^*), z_{\max}(s + t^*)]$. -/
@[simp, grind =]
theorem determineFRGRConstants_poly (a b n : ℕ) (s : ℤ) :
    (determineFRGRConstants a b n s).poly =
      Polynomial.weightedBestUniformApproximant
        (zMin a b ((s : ℝ) + tStar a b)) (zMax a b ((s : ℝ) + tStar a b)) n
        (posRootWeight b (zMin_pos a b ((s : ℝ) + tStar a b)))
        (invRootMap b (zMin_pos a b ((s : ℝ) + tStar a b))) := rfl

/-- The polynomial produced by `determineFRGRConstants a b n s` has degree at most $n$. -/
theorem determineFRGRConstants_poly_mem_degreeLE (a b n : ℕ) (s : ℤ) :
    (determineFRGRConstants a b n s).poly ∈ Polynomial.degreeLE ℝ n :=
  Polynomial.weightedBestUniformApproximant_mem_degreeLE _ _ _ _ _

/-- The global peak relative error $\sup_{x > 0} |\widetilde{e}(x)|$ of the FRGR approximation with
offset $c$ and polynomial $p$. -/
noncomputable def peakRelError (a b : ℕ) (c : ℝ) (p : ℝ[X]) : ℝ :=
  sSup ((fun x : ℝ ↦ |relError a b c p x|) '' Set.Ioi 0)

/-- Definitional unfolding of `peakRelError`. -/
theorem peakRelError_def (a b : ℕ) (c : ℝ) (p : ℝ[X]) :
    peakRelError a b c p = sSup ((fun x : ℝ ↦ |relError a b c p x|) '' Set.Ioi 0) := rfl

/-- The set of magnitudes $|\widetilde{e}(x)|$ for $x > 0$ is bounded above whenever $a, b > 0$. -/
theorem bddAbove_abs_relError_image {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) (p : ℝ[X]) :
    BddAbove ((fun x : ℝ ↦ |relError a b c p x|) '' Set.Ioi 0) := by
  refine ⟨‖posRootWeight b (zMin_pos a b c) *
      (invRootMap b (zMin_pos a b c) -
        p.toContinuousMapOn (Set.Icc (zMin a b c) (zMax a b c)))‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact abs_relError_le_norm_posRootWeight hb c p (zMin_pos a b c) hx
    (auxZ_mem_Icc_zMin_zMax ha hb c hx)

/-- When $\gcd(a, b) = 1$ and $a, b > 0$, the global peak relative error on $(0, \infty)$ equals
the uniform weighted residual norm of $p$ on $[z_{\min}(c), z_{\max}(c)]$. -/
theorem peakRelError_eq_norm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (c : ℝ) (p : ℝ[X]) :
    peakRelError a b c p =
      ‖posRootWeight b (zMin_pos a b c) *
        (invRootMap b (zMin_pos a b c) -
          p.toContinuousMapOn (Set.Icc (zMin a b c) (zMax a b c)))‖ := by
  rw [peakRelError_def]
  have hne : ((fun x : ℝ ↦ |relError a b c p x|) '' Set.Ioi 0).Nonempty :=
    ⟨|relError a b c p 1|, 1, zero_lt_one, rfl⟩
  have hbdd := bddAbove_abs_relError_image ha hb c p
  have hnonneg : 0 ≤ sSup ((fun x : ℝ ↦ |relError a b c p x|) '' Set.Ioi 0) :=
    (abs_nonneg _).trans (le_csSup hbdd ⟨1, zero_lt_one, rfl⟩)
  refine le_antisymm (csSup_le hne ?_) ((ContinuousMap.norm_le _ hnonneg).mpr fun z ↦ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact abs_relError_le_norm_posRootWeight hb c p (zMin_pos a b c) hx
      (auxZ_mem_Icc_zMin_zMax ha hb c hx)
  · have hz_mem : z.1 ∈ auxZ a b c '' Set.Ioi 0 := by
      rw [image_auxZ_Ioi_eq_Icc ha hb hcop c]; exact z.2
    rcases hz_mem with ⟨x, hx, hzx⟩
    have hpt : relError a b c p x =
        ((posRootWeight b (zMin_pos a b c) *
          (invRootMap b (zMin_pos a b c) -
            p.toContinuousMapOn (Set.Icc (zMin a b c) (zMax a b c))) :
            C(Set.Icc (zMin a b c) (zMax a b c), ℝ)) z) := by
      have hsub : z = ⟨auxZ a b c x, auxZ_mem_Icc_zMin_zMax ha hb c hx⟩ := Subtype.ext hzx.symm
      rw [hsub]
      exact relError_eq_posRootWeight_mul_sub hb c p (zMin_pos a b c) hx
        (auxZ_mem_Icc_zMin_zMax ha hb c hx)
    rw [Real.norm_eq_abs, ← hpt]
    exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- The peak relative error achieved by `determineFRGRConstants a b n s` is independent of $s$ and
equals the degree-$n$ minimax relative error on $[1, \rho(t^*)]$. -/
theorem determineFRGRConstants_peakRelError {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (n : ℕ) (s : ℤ) :
    peakRelError a b (determineFRGRConstants a b n s).c (determineFRGRConstants a b n s).poly =
      Polynomial.weightedBestUniformError 1 (rhoOfT a b (tStar a b)) n
        (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one) := by
  set c : ℝ := (s : ℝ) + tStar a b
  rw [determineFRGRConstants_c, determineFRGRConstants_poly, peakRelError_eq_norm ha hb hcop,
    Polynomial.weightedBestUniformApproximant_norm_eq,
    weightedBestUniformError_posRootWeight_eq_unit b n (zMin_pos a b c),
    ← rho_def a b c, rho_add_tStar_eq ha hb s]

/-- **Joint global optimality of `determineFRGRConstants`**: for coprime $a, b > 0$, every degree
$n$, and every integer shift $s$, the constants $(c, p)$ produced by `determineFRGRConstants`
globally minimize `peakRelError a b` over all $c' \in \mathbb{R}$ and all $p' \in \mathcal{P}_n$.
-/
theorem determineFRGRConstants_optimal {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (n : ℕ) (s : ℤ) {c' : ℝ} {p' : ℝ[X]}
    (hp' : p' ∈ Polynomial.degreeLE ℝ n) :
    peakRelError a b (determineFRGRConstants a b n s).c (determineFRGRConstants a b n s).poly ≤
      peakRelError a b c' p' := by
  rw [determineFRGRConstants_peakRelError ha hb hcop n s, peakRelError_eq_norm ha hb hcop c' p']
  have hrho_le : rhoOfT a b (tStar a b) ≤ rho a b c' := by
    rw [← rho_add_tStar_eq ha hb s]; exact rho_add_tStar_le ha hb hcop s c'
  have h1_le : 1 ≤ rhoOfT a b (tStar a b) := by
    rw [← rho_add_tStar_eq ha hb s]; exact (one_lt_rho ha hb _).le
  have herr_le : Polynomial.weightedBestUniformError 1 (rhoOfT a b (tStar a b)) n
        (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one) ≤
      Polynomial.weightedBestUniformError 1 (rho a b c') n
        (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one) := by
    rcases eq_or_lt_of_le hrho_le with hEq | hlt
    · rw [hEq]
    · exact (weightedBestUniformError_unit_strictMono hb n h1_le hlt).le
  refine herr_le.trans ?_
  rw [rho_def, ← weightedBestUniformError_posRootWeight_eq_unit b n (zMin_pos a b c')]
  exact Polynomial.weightedBestUniformError_le_of_mem_degreeLE _ _ hp'

/-- **Joint uniqueness of optimal FRGR constants**: a pair $(c', p') \in \mathbb{R} \times
\mathcal{P}_n$ achieves the global minimum peak relative error if and only if $c' = s' + t^*$ and
$p'$ is the unique minimax polynomial of `determineFRGRConstants a b n s'` for some $s' \in
\mathbb{Z}$. -/
theorem determineFRGRConstants_optimal_eq_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (n : ℕ) (s : ℤ) {c' : ℝ} {p' : ℝ[X]}
    (hp' : p' ∈ Polynomial.degreeLE ℝ n) :
    peakRelError a b c' p' =
        peakRelError a b (determineFRGRConstants a b n s).c
          (determineFRGRConstants a b n s).poly ↔
      ∃ s' : ℤ, c' = (s' : ℝ) + tStar a b ∧ p' = (determineFRGRConstants a b n s').poly := by
  constructor
  · intro hEq
    rw [determineFRGRConstants_peakRelError ha hb hcop n s,
      peakRelError_eq_norm ha hb hcop c' p'] at hEq
    have hfr : Int.fract c' = tStar a b := by
      by_contra hne
      have hrho_lt : rhoOfT a b (tStar a b) < rho a b c' := by
        rw [← rho_add_tStar_eq ha hb s]; exact rho_add_tStar_lt_of_fract_ne ha hb hcop s hne
      have h1_le : 1 ≤ rhoOfT a b (tStar a b) := by
        rw [← rho_add_tStar_eq ha hb s]; exact (one_lt_rho ha hb _).le
      have hlt := weightedBestUniformError_unit_strictMono hb n h1_le hrho_lt
      rw [rho_def, ← weightedBestUniformError_posRootWeight_eq_unit b n (zMin_pos a b c')] at hlt
      have hle := Polynomial.weightedBestUniformError_le_of_mem_degreeLE (a := zMin a b c')
        (b := zMax a b c') (posRootWeight b (zMin_pos a b c'))
        (invRootMap b (zMin_pos a b c')) hp'
      linarith
    have hc' : c' = (⌊c'⌋ : ℝ) + tStar a b := by rw [← hfr, Int.floor_add_fract c']
    refine ⟨⌊c'⌋, hc', ?_⟩
    rw [determineFRGRConstants_poly, ← hc']
    have hnorm_eq : ‖posRootWeight b (zMin_pos a b c') *
          (invRootMap b (zMin_pos a b c') -
            p'.toContinuousMapOn (Set.Icc (zMin a b c') (zMax a b c')))‖ =
        Polynomial.weightedBestUniformError (zMin a b c') (zMax a b c') n
          (posRootWeight b (zMin_pos a b c')) (invRootMap b (zMin_pos a b c')) := by
      rw [hEq, weightedBestUniformError_posRootWeight_eq_unit b n (zMin_pos a b c'), ← rho_def,
        hc', rho_add_tStar_eq ha hb ⌊c'⌋]
    exact (Polynomial.weightedBestUniformApproximant_eq_of_norm_eq (zMin_lt_zMax ha hb c')
      (posRootWeight_pos b (zMin_pos a b c')) hp' hnorm_eq).symm
  · rintro ⟨s', rfl, rfl⟩
    change peakRelError a b (determineFRGRConstants a b n s').c
        (determineFRGRConstants a b n s').poly =
      peakRelError a b (determineFRGRConstants a b n s).c
        (determineFRGRConstants a b n s).poly
    rw [determineFRGRConstants_peakRelError ha hb hcop n s',
      determineFRGRConstants_peakRelError ha hb hcop n s]

/-- **Exact degree and leading-coefficient sign of the FRGR minimax polynomial**: for all
$a, b > 0$, degree $n$, and shift $s \in \mathbb{Z}$, `(determineFRGRConstants a b n s).poly` has
exact degree $n$ and leading coefficient of strict sign $(-1)^n$. -/
theorem determineFRGRConstants_poly_degree_and_sign {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) (s : ℤ) :
    let p := (determineFRGRConstants a b n s).poly
    p.degree = (n : WithBot ℕ) ∧ 0 < (-1 : ℝ) ^ n * p.leadingCoeff :=
  weightedBestUniformApproximant_posRootWeight_degree_and_sign hb n
    (zMin_pos a b _) (zMin_lt_zMax ha hb _)

/-! ### Concrete Intended-Domain Specializations -/

private lemma rpow_inv_lt_iff {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ (1 / (k : ℝ)) < x ↔ (2 : ℝ) < x ^ k := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h1 : ((2 : ℝ) ^ (1 / (k : ℝ))) ^ k = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      one_div_mul_cancel hk_ne, Real.rpow_one]
  refine ⟨fun h ↦ h1 ▸ pow_lt_pow_left₀ h (Real.rpow_pos_of_pos (by norm_num) _).le hk.ne',
    fun h ↦ by by_contra hge; linarith [pow_le_pow_left₀ hx.le (not_lt.mp hge) k]⟩

private lemma lt_rpow_inv_iff {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    x < (2 : ℝ) ^ (1 / (k : ℝ)) ↔ x ^ k < (2 : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h1 : ((2 : ℝ) ^ (1 / (k : ℝ))) ^ k = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      one_div_mul_cancel hk_ne, Real.rpow_one]
  refine ⟨fun h ↦ h1 ▸ pow_lt_pow_left₀ h hx.le hk.ne', fun h ↦ by
    by_contra hge
    linarith [pow_le_pow_left₀ (Real.rpow_pos_of_pos (by norm_num) _).le (not_lt.mp hge) k]⟩

private lemma phi_three_bounds : (3 / 2 : ℝ) < phi 3 ∧ phi 3 < 2 := by
  rw [phi_of_ne_zero (by norm_num : (3 : ℝ) ≠ 0)]
  have h2_gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 / (3 : ℝ)) := by
    simpa using (lt_rpow_inv_iff (k := 3) (by omega) zero_lt_one).mpr (by norm_num)
  have hsub_pos : 0 < (2 : ℝ) ^ (1 / (3 : ℝ)) - 1 := by linarith
  have hhi : (2 : ℝ) ^ (1 / (3 : ℝ)) < 9 / 7 := by
    simpa using (rpow_inv_lt_iff (k := 3) (by omega) (by norm_num : (0 : ℝ) < 9 / 7)).mpr
      (by norm_num)
  have hlo : (5 / 4 : ℝ) < (2 : ℝ) ^ (1 / (3 : ℝ)) := by
    simpa using (lt_rpow_inv_iff (k := 3) (by omega) (by norm_num : (0 : ℝ) < 5 / 4)).mpr
      (by norm_num)
  have h1 : (7 / 2 : ℝ) < 1 / ((2 : ℝ) ^ (1 / (3 : ℝ)) - 1) := by
    rw [lt_div_iff₀ hsub_pos]; linarith
  have h2 : 1 / ((2 : ℝ) ^ (1 / (3 : ℝ)) - 1) < 4 := by
    rw [div_lt_iff₀ hsub_pos]; linarith
  exact ⟨by linarith, by linarith⟩

/-- For $\gamma = 3$ (FRSR), $\bar{r}(3) = 1$. -/
theorem rBar_three : rBar 3 = 1 := by
  obtain ⟨hlo, hhi⟩ := phi_three_bounds
  rw [rBar_def]
  exact (Nat.floor_eq_iff (by norm_num; linarith)).mpr
    ⟨by norm_num; linarith, by norm_num; linarith⟩

/-- For FRSR ($a = 1, b = 2$), the optimal fractional offset is $t^*(1, 2) = 1 / 2$. -/
theorem tStar_frsr : tStar 1 2 = 1 / 2 := by
  rw [tStar_of_min_eq_one (by decide : min 1 2 = 1), show (1 + 2 : ℕ) = 3 by rfl,
    rBar_three, show max 1 2 = 2 by decide]
  obtain ⟨hlo, _⟩ := phi_three_bounds
  have ht1_gt : (1 / 2 : ℝ) < t1 3 := by rw [t1_def, rBar_three]; push_cast; linarith
  rw [clamp_eq_hi (by norm_num) (by norm_num; exact ht1_gt.le)]
  norm_num

/-- For FRSR ($a = 1, b = 2$) with $s = -1$, the optimal offset constant is $c = -1 / 2$. -/
theorem determineFRGRConstants_frsr_c (n : ℕ) :
    (determineFRGRConstants 1 2 n (-1)).c = -1 / 2 := by
  rw [determineFRGRConstants_c, tStar_frsr]; norm_num

/-- For FRSR ($a = 1, b = 2$) at $c = -1 / 2$, $z_{\min} = 3 / 4$. -/
theorem zMin_frsr : zMin 1 2 (-1 / 2) = 3 / 4 := by
  have hfl : ⌊(-1 / 2 : ℝ)⌋ = -1 := Int.floor_eq_iff.mpr (by norm_num)
  have hfr : Int.fract (-1 / 2 : ℝ) = 1 / 2 := by rw [Int.fract, hfl]; norm_num
  have hrα : rAlpha 1 2 (-1 / 2) = 0 := by rw [rAlpha_def]; simp
  rw [zMin_def, hrα, show min 1 2 = 1 by decide, zeta_def, hfl, hfr]; norm_num

/-- For FRSR ($a = 1, b = 2$) at $c = -1 / 2$, $z_{\max} = 27 / 32$. -/
theorem zMax_frsr : zMax 1 2 (-1 / 2) = 27 / 32 := by
  have hfl : ⌊(-1 / 2 : ℝ)⌋ = -1 := Int.floor_eq_iff.mpr (by norm_num)
  have hfr : Int.fract (-1 / 2 : ℝ) = 1 / 2 := by rw [Int.fract, hfl]; norm_num
  obtain ⟨hlo, _⟩ := phi_three_bounds
  have ht1_gt : (1 / 2 : ℝ) < t1 3 := by rw [t1_def, rBar_three]; push_cast; linarith
  have hrγ : rGamma 1 2 (-1 / 2) = 1 := by
    rw [rGamma_def, hfr, show (1 + 2 : ℕ) = 3 by rfl, rBar_three,
      ite_eq_left_iff.mpr fun h ↦ absurd ht1_gt h]
  rw [zMax_def, hrγ, show (1 + 2 : ℕ) = 3 by rfl, zeta_def, hfl, hfr]; norm_num

private lemma weightedBestUniformApproximant_one_congr {b : ℕ} {z₁ z₂ z₁' z₂' : ℝ}
    (hz₁ : 0 < z₁) (hz₁' : 0 < z₁') (h1 : z₁ = z₁') (h2 : z₂ = z₂') :
    Polynomial.weightedBestUniformApproximant z₁ z₂ 1 (posRootWeight b hz₁) (invRootMap b hz₁) =
      Polynomial.weightedBestUniformApproximant z₁' z₂' 1
        (posRootWeight b hz₁') (invRootMap b hz₁') := by subst h1 h2; rfl

private lemma norm_posRootWeight_sub_congr {b : ℕ} {z₁ z₂ z₁' z₂' : ℝ}
    (hz₁ : 0 < z₁) (hz₁' : 0 < z₁') (p : ℝ[X]) (h1 : z₁ = z₁') (h2 : z₂ = z₂') :
    ‖posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂))‖ =
      ‖posRootWeight b hz₁' * (invRootMap b hz₁' - p.toContinuousMapOn (Set.Icc z₁' z₂'))‖ := by
  subst h1 h2; rfl

/-- For linear FRSR ($a = 1, b = 2, n = 1, s = -1$), `determineFRGRConstants` yields
`linearMinimaxPoly 2 (3 / 4) (27 / 32)`. -/
theorem determineFRGRConstants_frsr_poly :
    (determineFRGRConstants 1 2 1 (-1)).poly = linearMinimaxPoly 2 (3 / 4) (27 / 32) := by
  have hc : ((-1 : ℤ) : ℝ) + tStar 1 2 = -1 / 2 := by rw [tStar_frsr]; norm_num
  have hzMin : zMin 1 2 (((-1 : ℤ) : ℝ) + tStar 1 2) = 3 / 4 := by rw [hc, zMin_frsr]
  have hzMax : zMax 1 2 (((-1 : ℤ) : ℝ) + tStar 1 2) = 27 / 32 := by rw [hc, zMax_frsr]
  rw [determineFRGRConstants_poly,
    weightedBestUniformApproximant_one_congr (zMin_pos 1 2 _) (by norm_num) hzMin hzMax]
  exact weightedBestUniformApproximant_one_eq_linearMinimaxPoly (by omega) (by norm_num)
    (by norm_num)

/-- For linear FRSR ($a = 1, b = 2, n = 1, s = -1$), the peak relative error equals
`linearMinimaxEps 2 (3 / 4) (27 / 32)`. -/
theorem peakRelError_frsr :
    peakRelError 1 2 (-1 / 2) (determineFRGRConstants 1 2 1 (-1)).poly =
      linearMinimaxEps 2 (3 / 4) (27 / 32) := by
  rw [peakRelError_eq_norm (by omega) (by omega) (by decide), determineFRGRConstants_frsr_poly,
    norm_posRootWeight_sub_congr _ (by norm_num) _ zMin_frsr zMax_frsr]
  exact norm_linearMinimaxPoly_eq_eps (by omega) (by norm_num) (by norm_num)

/-- For $\gamma = 2$ (reciprocal), $\bar{r}(2) = 1$. -/
theorem rBar_two : rBar 2 = 1 := by
  rw [rBar_def, Nat.cast_ofNat, phi_two]
  exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by norm_num, by norm_num⟩

/-- For $\gamma = 2$ (reciprocal), $t_1(2) = \sqrt{2} - 1$. -/
theorem t1_two : t1 2 = Real.sqrt 2 - 1 := by
  rw [t1_def, Nat.cast_ofNat, phi_two, rBar_two, Nat.cast_one]

/-- For the reciprocal function ($a = 1, b = 1$), $t^*(1, 1) = \sqrt{2} - 1$. -/
theorem tStar_frcp : tStar 1 1 = Real.sqrt 2 - 1 := by
  rw [tStar_of_min_eq_one (by decide : min 1 1 = 1), show (1 + 1 : ℕ) = 2 by rfl,
    show max 1 1 = 1 by decide, t1_two, rBar_two]
  exact clamp_eq_self (by norm_num) (by norm_num)

/-- For the reciprocal function ($a = 1, b = 1$) with $s = -1$, $c = \sqrt{2} - 2$. -/
theorem determineFRGRConstants_frcp_c (n : ℕ) :
    (determineFRGRConstants 1 1 n (-1)).c = Real.sqrt 2 - 2 := by
  rw [determineFRGRConstants_c, tStar_frcp]; norm_num; ring

/-- For the reciprocal function ($a = 1, b = 1$) at $c = \sqrt{2} - 2$,
$z_{\min} = \sqrt{2} / 2$. -/
theorem zMin_frcp : zMin 1 1 (Real.sqrt 2 - 2) = Real.sqrt 2 / 2 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hfl : ⌊Real.sqrt 2 - 2⌋ = -1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num⟩
  have hfr : Int.fract (Real.sqrt 2 - 2) = Real.sqrt 2 - 1 := by
    rw [Int.fract, hfl]; push_cast; ring
  have hrα : rAlpha 1 1 (Real.sqrt 2 - 2) = 0 := by rw [rAlpha_def]; simp
  rw [zMin_def, hrα, show min 1 1 = 1 by decide, zeta_def, hfl, hfr]; norm_num; ring

/-- For the reciprocal function ($a = 1, b = 1$) at $c = \sqrt{2} - 2$,
$z_{\max} = (3 + 2 \sqrt{2}) / 8$. -/
theorem zMax_frcp : zMax 1 1 (Real.sqrt 2 - 2) = (3 + 2 * Real.sqrt 2) / 8 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfl : ⌊Real.sqrt 2 - 2⌋ = -1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num⟩
  have hfr : Int.fract (Real.sqrt 2 - 2) = Real.sqrt 2 - 1 := by
    rw [Int.fract, hfl]; push_cast; ring
  have hrγ : rGamma 1 1 (Real.sqrt 2 - 2) = 0 := by
    rw [rGamma_def, hfr, show (1 + 1 : ℕ) = 2 by rfl, t1_two, rBar_two,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl (Real.sqrt 2 - 1))]
  rw [zMax_def, hrγ, show (1 + 1 : ℕ) = 2 by rfl, zeta_def, hfl, hfr]
  norm_num; nlinarith [hsq2]

/-- For the linear reciprocal approximation ($a = 1, b = 1, n = 1, s = -1$),
`determineFRGRConstants` yields `linearMinimaxPoly 1 (√2 / 2) ((3 + 2√2) / 8)`. -/
theorem determineFRGRConstants_frcp_poly :
    (determineFRGRConstants 1 1 1 (-1)).poly =
      linearMinimaxPoly 1 (Real.sqrt 2 / 2) ((3 + 2 * Real.sqrt 2) / 8) := by
  have hc : ((-1 : ℤ) : ℝ) + tStar 1 1 = Real.sqrt 2 - 2 := by
    rw [tStar_frcp]; push_cast; ring
  have hzMin : zMin 1 1 (((-1 : ℤ) : ℝ) + tStar 1 1) = Real.sqrt 2 / 2 := by
    rw [hc, zMin_frcp]
  have hzMax : zMax 1 1 (((-1 : ℤ) : ℝ) + tStar 1 1) = (3 + 2 * Real.sqrt 2) / 8 := by
    rw [hc, zMax_frcp]
  have hlt : Real.sqrt 2 / 2 < (3 + 2 * Real.sqrt 2) / 8 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2lt : 2 * Real.sqrt 2 < 3 :=
      (sq_lt_sq₀ (by positivity) (by norm_num)).mp (by nlinarith [hsq2])
    linarith
  rw [determineFRGRConstants_poly,
    weightedBestUniformApproximant_one_congr (zMin_pos 1 1 _) (by positivity) hzMin hzMax]
  exact weightedBestUniformApproximant_one_eq_linearMinimaxPoly zero_lt_one (by positivity) hlt

/-- For the linear reciprocal approximation ($a = 1, b = 1, n = 1, s = -1$), the peak relative
error equals `linearMinimaxEps 1 (√2 / 2) ((3 + 2√2) / 8)`. -/
theorem peakRelError_frcp :
    peakRelError 1 1 (Real.sqrt 2 - 2) (determineFRGRConstants 1 1 1 (-1)).poly =
      linearMinimaxEps 1 (Real.sqrt 2 / 2) ((3 + 2 * Real.sqrt 2) / 8) := by
  have hlt : Real.sqrt 2 / 2 < (3 + 2 * Real.sqrt 2) / 8 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2lt : 2 * Real.sqrt 2 < 3 :=
      (sq_lt_sq₀ (by positivity) (by norm_num)).mp (by nlinarith [hsq2])
    linarith
  rw [peakRelError_eq_norm (by omega) (by omega) (by decide), determineFRGRConstants_frcp_poly,
    norm_posRootWeight_sub_congr _ (by positivity) _ zMin_frcp zMax_frcp]
  exact norm_linearMinimaxPoly_eq_eps zero_lt_one (by positivity) hlt

private lemma phi_four_bounds : (2 : ℝ) < phi 4 ∧ phi 4 < 7 / 3 := by
  rw [phi_of_ne_zero (by norm_num : (4 : ℝ) ≠ 0)]
  have h2_gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 / (4 : ℝ)) := by
    simpa using (lt_rpow_inv_iff (k := 4) (by omega) zero_lt_one).mpr (by norm_num)
  have hsub_pos : 0 < (2 : ℝ) ^ (1 / (4 : ℝ)) - 1 := by linarith
  have hhi : (2 : ℝ) ^ (1 / (4 : ℝ)) < 6 / 5 := by
    simpa using (rpow_inv_lt_iff (k := 4) (by omega) (by norm_num : (0 : ℝ) < 6 / 5)).mpr
      (by norm_num)
  have hlo : (19 / 16 : ℝ) < (2 : ℝ) ^ (1 / (4 : ℝ)) := by
    simpa using (lt_rpow_inv_iff (k := 4) (by omega) (by norm_num : (0 : ℝ) < 19 / 16)).mpr
      (by norm_num)
  have h1 : (5 : ℝ) < 1 / ((2 : ℝ) ^ (1 / (4 : ℝ)) - 1) := by
    rw [lt_div_iff₀ hsub_pos]; linarith
  have h2 : 1 / ((2 : ℝ) ^ (1 / (4 : ℝ)) - 1) < 16 / 3 := by
    rw [div_lt_iff₀ hsub_pos]; linarith
  exact ⟨by linarith, by linarith⟩

/-- For $\gamma = 4$ (reciprocal cube root), $\bar{r}(4) = 2$. -/
theorem rBar_four : rBar 4 = 2 := by
  obtain ⟨hlo, hhi⟩ := phi_four_bounds
  rw [rBar_def]
  exact (Nat.floor_eq_iff (by norm_num; linarith)).mpr
    ⟨by norm_num; linarith, by norm_num; linarith⟩

/-- For $\gamma = 4$ (reciprocal cube root), $t_1(4) < 1 / 3$. -/
theorem t1_four_lt_one_third : t1 4 < 1 / 3 := by
  obtain ⟨_, hhi⟩ := phi_four_bounds
  rw [t1_def, rBar_four]; push_cast; linarith

/-- For the reciprocal cube root ($a = 1, b = 3$), clamping $t_1(4)$ to $[1 / 3, 2 / 3]$ yields
$t^*(1, 3) = 1 / 3$. -/
theorem tStar_frcr : tStar 1 3 = 1 / 3 := by
  rw [tStar_of_min_eq_one (by decide : min 1 3 = 1), show (1 + 3 : ℕ) = 4 by rfl,
    show max 1 3 = 3 by decide, rBar_four]
  rw [clamp_eq_lo (by norm_num; exact t1_four_lt_one_third.le) (by norm_num)]
  norm_num

/-- For the reciprocal cube root ($a = 1, b = 3$), choosing the clamped optimal offset $c = 1 / 3$
strictly improves the interval aspect ratio $\rho$ over the unclamped choice $c = t_1(4)$. -/
theorem rho_frcr_lt_t1 : rho 1 3 (1 / 3) < rho 1 3 (t1 4) := by
  have ht1_mem := t1_mem_Ioo (k := 4) (by omega)
  have hfr : Int.fract (t1 4) = t1 4 := Int.fract_eq_self.mpr ⟨ht1_mem.1.le, ht1_mem.2⟩
  have hne : Int.fract (t1 4) ≠ tStar 1 3 := by
    rw [hfr, tStar_frcr]; exact t1_four_lt_one_third.ne
  have h := rho_add_tStar_lt_of_fract_ne (a := 1) (b := 3) (by omega) (by omega) (by decide) 0 hne
  simpa [tStar_frcr] using h

/-- For $x^{-2/3}$ ($a = 2, b = 3$, with $\alpha = 2 \ge 2$), the optimal fractional offset is
$t^*(2, 3) = \sqrt{2} - 1$. -/
theorem tStar_two_three : tStar 2 3 = Real.sqrt 2 - 1 := by
  rw [tStar_of_two_le_min (by decide : 2 ≤ min 2 3), ← Nat.cast_min,
    show min 2 3 = 2 by decide, Nat.cast_ofNat, t0_two]

end

end Papers.arxiv_2307_15600
