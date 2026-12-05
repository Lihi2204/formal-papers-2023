module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Elizabeth Thomas, K Vishnu
   Namboothiri, "A computable formula for evaluating the mean square sum of $L$-functions",
   arXiv:2307.01889, https://arxiv.org/abs/2307.01889v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01889.Defs
public import Papers.arxiv_2307_01889.ChebyshevTrigonometric
public import Papers.arxiv_2307_01889.LValueAndSineRecursion
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import TauCeti.NumberTheory.DirichletCharacter.Even

/-!
# Character Parity Orthogonality, Exponential Reflection, and Bernoulli-Binomial Cancellations

This module formalizes the intermediate algebraic and trigonometric identities used in the proofs
of Theorems 3.2 and 3.4 of Thomas and Namboothiri (`arXiv:2307.01889v1`):

- `Papers.arxiv_2307_01889.sum_odd_char_mul_star_eq` and
  `Papers.arxiv_2307_01889.sum_even_char_mul_star_eq`: parity-filtered Dirichlet character
  orthogonality modulo $k \ge 3$ (Sections 3.1 and 3.2).
- `Papers.arxiv_2307_01889.sum_pow_mul_cexp_neg_eq`: exponential power sum reflection identity
  (Equation `(13)`, citing Proposition 2.1 of Thomas and Namboothiri 2023).
- `Papers.arxiv_2307_01889.sum_choose_mul_bernoulli_Icc_even_bound` and
  `Papers.arxiv_2307_01889.bernoulli_binom_alternating_sum_eq_zero`: Bernoulli-binomial
  cancellations proving $\Sigma_0 = 0$, $\Sigma_1 + \Sigma_2 = 0$, $\Sigma'_0 = 0$, and
  $\Sigma'_1 = \Sigma'_2$.
- `Papers.arxiv_2307_01889.sigma2Gen` and
  `Papers.arxiv_2307_01889.sum_bernoulli_re_exp_prod_eq_sigma2Gen`: unified contraction of the
  quadratic exponential power sum into $\Sigma_2$ and $\Sigma'_2$ via Lemma 3.1.

## Source correspondence (`main.tex`, `arXiv:2307.01889`)

- Section 3.1 (`\label{prod}`, line 241; `\label{g(p)f(q)}`, line 259; `\label{sigma1}`,
  line 308; `\label{sigma2}`, line 319): `sum_odd_char_mul_star_eq`,
  `sum_pow_mul_cexp_neg_eq`, `sum_choose_mul_bernoulli_Icc_even_bound`,
  `bernoulli_binom_alternating_sum_eq_zero`.
- Section 3.2 (`\label{first sum}`, line 509; `\label{sigma2'}`, line 558):
  `sum_even_char_mul_star_eq`, `sigma2Gen`, `sum_bernoulli_re_exp_prod_eq_sigma2Gen`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01889

open Finset Complex ZMod
open scoped Real

/-! ### 1. Character parity orthogonality for $k \ge 3$ -/

section CharacterOrthogonality

/-- For $k \ge 3$, $(-1 : \mathbb{Z}/k\mathbb{Z}) \neq 1$. -/
private lemma neg_one_ne_one_zmod {k : ℕ} (hk : 3 ≤ k) :
    (-1 : ZMod k) ≠ 1 := by
  intro h
  obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_odd (R := ℂ) (n := k) (by omega : 2 < k)
  have h1 : χ (-1) = 1 := by rw [h, map_one]
  change χ (-1) = -1 at hχ
  rw [hχ] at h1
  norm_num at h1

/-- For a unit $u : (\mathbb{Z}/k\mathbb{Z})^\times$ and any Dirichlet character $\chi$,
$\overline{\chi(u)} = \chi(u^{-1})$. -/
private lemma star_dirichletChar_unit {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    (u : (ZMod k)ˣ) :
    star (χ (u : ZMod k)) = χ ((u⁻¹ : (ZMod k)ˣ) : ZMod k) := by
  have hmul : χ (u : ZMod k) * χ ((u⁻¹ : (ZMod k)ˣ) : ZMod k) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hpow1 : (χ (u : ZMod k)) ^ Fintype.card (ZMod k)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnorm : ‖χ (u : ZMod k)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow1 Fintype.card_ne_zero
  have hstar_mul : χ (u : ZMod k) * star (χ (u : ZMod k)) = 1 := by
    change χ (u : ZMod k) * starRingEnd ℂ (χ (u : ZMod k)) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hmul) (hstar_mul.trans hmul.symm)

/-- Local classical decidability for odd Dirichlet characters modulo `k`. -/
noncomputable local instance instDecidablePredDirichletCharOdd (k : ℕ) :
    DecidablePred (fun χ : DirichletCharacter ℂ k ↦ χ.Odd) :=
  Classical.decPred _

/-- Local classical decidability for even Dirichlet characters modulo `k`. -/
noncomputable local instance instDecidablePredDirichletCharEven (k : ℕ) :
    DecidablePred (fun χ : DirichletCharacter ℂ k ↦ χ.Even) :=
  Classical.decPred _

/-- Orthogonality over odd Dirichlet characters modulo $k \ge 3$ (Section 3.1, line 236 of
`arXiv:2307.01889`): for units $m, n \in (\mathbb{Z}/k\mathbb{Z})^\times$,
$$\sum_{\substack{\chi \pmod{k} \\ \chi \text{ odd}}} \chi(m)\overline{\chi(n)} =
\begin{cases}
\frac{\phi(k)}{2} & \text{if } m = n, \\
-\frac{\phi(k)}{2} & \text{if } m = -n, \\
0 & \text{otherwise.}
\end{cases}$$ -/
theorem sum_odd_char_mul_star_eq {k : ℕ} [NeZero k] (hk : 3 ≤ k) {m n : ZMod k}
    (hm : IsUnit m) (hn : IsUnit n) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ.Odd), χ m * star (χ n) =
      if m = n then (k.totient : ℂ) / 2
      else if m = -n then -((k.totient : ℂ) / 2)
      else 0 := by
  classical
  obtain ⟨u, rfl⟩ := hm
  obtain ⟨v, rfl⟩ := hn
  have hfilt :
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ.Odd),
          χ (u : ZMod k) * star (χ (v : ZMod k)) =
        (1 / 2 : ℂ) * ∑ χ : DirichletCharacter ℂ k,
          (1 - χ (-1)) * (χ (u : ZMod k) * star (χ (v : ZMod k))) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rcases DirichletCharacter.even_or_odd χ with heven | hodd
    · rw [ite_eq_right heven.not_odd]
      change (0 : ℂ) = 1 / 2 * ((1 - χ (-1)) * _)
      change χ (-1) = 1 at heven
      rw [heven]
      ring
    · rw [ite_eq_left hodd]
      change χ (-1) = -1 at hodd
      rw [hodd]
      ring
  rw [hfilt]
  have hterm (χ : DirichletCharacter ℂ k) :
      (1 - χ (-1)) * (χ (u : ZMod k) * star (χ (v : ZMod k))) =
        χ ((u * v⁻¹ : (ZMod k)ˣ) : ZMod k) - χ ((-u * v⁻¹ : (ZMod k)ˣ) : ZMod k) := by
    rw [star_dirichletChar_unit]
    have h1 : χ (u : ZMod k) * χ ((v⁻¹ : (ZMod k)ˣ) : ZMod k) =
        χ ((u * v⁻¹ : (ZMod k)ˣ) : ZMod k) := by
      rw [← map_mul, Units.val_mul]
    have h2 : χ (-1) * (χ (u : ZMod k) * χ ((v⁻¹ : (ZMod k)ˣ) : ZMod k)) =
        χ ((-u * v⁻¹ : (ZMod k)ˣ) : ZMod k) := by
      rw [← map_mul, ← map_mul, Units.val_mul, Units.val_neg]
      congr 1
      ring
    linear_combination h1 - h2
  simp_rw [hterm, Finset.sum_sub_distrib, DirichletCharacter.sum_characters_eq]
  have hne_both : ¬ ((u : ZMod k) = (v : ZMod k) ∧ (u : ZMod k) = -(v : ZMod k)) := by
    rintro ⟨h1, h2⟩
    have hv_zero : (2 : ZMod k) * (v : ZMod k) = 0 := by
      have h : (v : ZMod k) = -(v : ZMod k) := h1.symm.trans h2
      linear_combination h
    have hv_inv : (2 : ZMod k) * ((v : ZMod k) * ((v⁻¹ : (ZMod k)ˣ) : ZMod k)) = 0 := by
      calc
        (2 : ZMod k) * ((v : ZMod k) * ((v⁻¹ : (ZMod k)ˣ) : ZMod k))
          = ((2 : ZMod k) * (v : ZMod k)) * ((v⁻¹ : (ZMod k)ˣ) : ZMod k) := by ring
        _ = 0 := by rw [hv_zero, zero_mul]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hv_inv
    have hm1 : (-1 : ZMod k) = 1 := by
      calc
        (-1 : ZMod k) = 1 - (2 : ZMod k) := by ring
        _ = 1 - 0 := by rw [hv_inv]
        _ = 1 := sub_zero 1
    exact neg_one_ne_one_zmod hk hm1
  have hu1 : ((u * v⁻¹ : (ZMod k)ˣ) : ZMod k) = 1 ↔ (u : ZMod k) = (v : ZMod k) := by
    rw [Units.val_mul]
    constructor
    · intro h
      calc
        (u : ZMod k) = ((u : ZMod k) * ((v⁻¹ : (ZMod k)ˣ) : ZMod k)) * (v : ZMod k) := by
          rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        _ = (v : ZMod k) := by rw [h, one_mul]
    · intro h
      rw [h, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hu2 : ((-u * v⁻¹ : (ZMod k)ˣ) : ZMod k) = 1 ↔ (u : ZMod k) = -(v : ZMod k) := by
    rw [Units.val_mul, Units.val_neg]
    constructor
    · intro h
      calc
        (u : ZMod k) = -((-(u : ZMod k) * ((v⁻¹ : (ZMod k)ˣ) : ZMod k)) * (v : ZMod k)) := by
          rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, neg_neg]
        _ = -(v : ZMod k) := by rw [h, one_mul]
    · intro h
      rw [h, neg_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  by_cases h1 : (u : ZMod k) = (v : ZMod k)
  · have h2 : ¬ ((u : ZMod k) = -(v : ZMod k)) := fun h2 ↦ hne_both ⟨h1, h2⟩
    rw [ite_eq_left (hu1.mpr h1), ite_eq_right (mt hu2.mp h2), ite_eq_left h1]
    ring
  · rw [ite_eq_right (mt hu1.mp h1), ite_eq_right h1]
    by_cases h2 : (u : ZMod k) = -(v : ZMod k)
    · rw [ite_eq_left (hu2.mpr h2), ite_eq_left h2]
      ring
    · rw [ite_eq_right (mt hu2.mp h2), ite_eq_right h2]
      ring

/-- Orthogonality over even Dirichlet characters modulo $k \ge 3$ (Section 3.2, line 507 of
`arXiv:2307.01889`): for units $m, n \in (\mathbb{Z}/k\mathbb{Z})^\times$,
$$\sum_{\substack{\chi \pmod{k} \\ \chi \text{ even}}} \chi(m)\overline{\chi(n)} =
\begin{cases}
\frac{\phi(k)}{2} & \text{if } m = n \text{ or } m = -n, \\
0 & \text{otherwise.}
\end{cases}$$ -/
theorem sum_even_char_mul_star_eq {k : ℕ} [NeZero k] (hk : 3 ≤ k) {m n : ZMod k}
    (hm : IsUnit m) (hn : IsUnit n) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ.Even), χ m * star (χ n) =
      if m = n ∨ m = -n then (k.totient : ℂ) / 2 else 0 := by
  classical
  obtain ⟨u, rfl⟩ := hm
  obtain ⟨v, rfl⟩ := hn
  have hfilt :
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ k ↦ χ.Even),
          χ (u : ZMod k) * star (χ (v : ZMod k)) =
        (1 / 2 : ℂ) * ∑ χ : DirichletCharacter ℂ k,
          (1 + χ (-1)) * (χ (u : ZMod k) * star (χ (v : ZMod k))) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rcases DirichletCharacter.even_or_odd χ with heven | hodd
    · rw [ite_eq_left heven]
      change χ (-1) = 1 at heven
      rw [heven]
      ring
    · rw [ite_eq_right hodd.not_even]
      change (0 : ℂ) = 1 / 2 * ((1 + χ (-1)) * _)
      change χ (-1) = -1 at hodd
      rw [hodd]
      ring
  rw [hfilt]
  have hterm (χ : DirichletCharacter ℂ k) :
      (1 + χ (-1)) * (χ (u : ZMod k) * star (χ (v : ZMod k))) =
        χ ((u * v⁻¹ : (ZMod k)ˣ) : ZMod k) + χ ((-u * v⁻¹ : (ZMod k)ˣ) : ZMod k) := by
    rw [star_dirichletChar_unit]
    have h1 : χ (u : ZMod k) * χ ((v⁻¹ : (ZMod k)ˣ) : ZMod k) =
        χ ((u * v⁻¹ : (ZMod k)ˣ) : ZMod k) := by
      rw [← map_mul, Units.val_mul]
    have h2 : χ (-1) * (χ (u : ZMod k) * χ ((v⁻¹ : (ZMod k)ˣ) : ZMod k)) =
        χ ((-u * v⁻¹ : (ZMod k)ˣ) : ZMod k) := by
      rw [← map_mul, ← map_mul, Units.val_mul, Units.val_neg]
      congr 1
      ring
    linear_combination h1 + h2
  simp_rw [hterm, Finset.sum_add_distrib, DirichletCharacter.sum_characters_eq]
  have hne_both : ¬ ((u : ZMod k) = (v : ZMod k) ∧ (u : ZMod k) = -(v : ZMod k)) := by
    rintro ⟨h1, h2⟩
    have hv_zero : (2 : ZMod k) * (v : ZMod k) = 0 := by
      have h : (v : ZMod k) = -(v : ZMod k) := h1.symm.trans h2
      linear_combination h
    have hv_inv : (2 : ZMod k) * ((v : ZMod k) * ((v⁻¹ : (ZMod k)ˣ) : ZMod k)) = 0 := by
      calc
        (2 : ZMod k) * ((v : ZMod k) * ((v⁻¹ : (ZMod k)ˣ) : ZMod k))
          = ((2 : ZMod k) * (v : ZMod k)) * ((v⁻¹ : (ZMod k)ˣ) : ZMod k) := by ring
        _ = 0 := by rw [hv_zero, zero_mul]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hv_inv
    have hm1 : (-1 : ZMod k) = 1 := by
      calc
        (-1 : ZMod k) = 1 - (2 : ZMod k) := by ring
        _ = 1 - 0 := by rw [hv_inv]
        _ = 1 := sub_zero 1
    exact neg_one_ne_one_zmod hk hm1
  have hu1 : ((u * v⁻¹ : (ZMod k)ˣ) : ZMod k) = 1 ↔ (u : ZMod k) = (v : ZMod k) := by
    rw [Units.val_mul]
    constructor
    · intro h
      calc
        (u : ZMod k) = ((u : ZMod k) * ((v⁻¹ : (ZMod k)ˣ) : ZMod k)) * (v : ZMod k) := by
          rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        _ = (v : ZMod k) := by rw [h, one_mul]
    · intro h
      rw [h, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hu2 : ((-u * v⁻¹ : (ZMod k)ˣ) : ZMod k) = 1 ↔ (u : ZMod k) = -(v : ZMod k) := by
    rw [Units.val_mul, Units.val_neg]
    constructor
    · intro h
      calc
        (u : ZMod k) = -((-(u : ZMod k) * ((v⁻¹ : (ZMod k)ˣ) : ZMod k)) * (v : ZMod k)) := by
          rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, neg_neg]
        _ = -(v : ZMod k) := by rw [h, one_mul]
    · intro h
      rw [h, neg_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  by_cases h1 : (u : ZMod k) = (v : ZMod k)
  · have h2 : ¬ ((u : ZMod k) = -(v : ZMod k)) := fun h2 ↦ hne_both ⟨h1, h2⟩
    rw [ite_eq_left (hu1.mpr h1), ite_eq_right (mt hu2.mp h2), ite_eq_left (Or.inl h1)]
    ring
  · rw [ite_eq_right (mt hu1.mp h1)]
    by_cases h2 : (u : ZMod k) = -(v : ZMod k)
    · rw [ite_eq_left (hu2.mpr h2), ite_eq_left (Or.inr h2)]
      ring
    · rw [ite_eq_right (mt hu2.mp h2), ite_eq_right (by tauto)]
      ring

end CharacterOrthogonality

/-! ### 2. Exponential power sum reflection identity (`\eqref{g(p)f(q)}`) -/

section ExponentialReflection

/-- For $k \ge 3$ and $m \in (\mathbb{Z}/k\mathbb{Z})^\times$,
$\sum_{s=1}^{k-1} e^{2\pi i m s / k} = -1$. -/
private lemma sum_cexp_Icc_eq_neg_one {k m : ℕ} (hk : 3 ≤ k) (hm : m ∈ coprimeResidues k) :
    ∑ s ∈ Finset.Icc 1 (k - 1),
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)) = -1 := by
  rw [mem_coprimeResidues_iff] at hm
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ))
  have hterm (s : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)) = ζ ^ s := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  have hζ_k : ζ ^ k = 1 := by
    rw [← Complex.exp_nat_mul]
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (k : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) =
        ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmk : (m : ℂ) = (n : ℂ) * (k : ℂ) := by
      have hmul := congrArg (fun z ↦ z * (k : ℂ)) hn
      have hdiv : 2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ) * (k : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp
      rw [hdiv] at hmul
      exact mul_right_cancel₀ hpi_ne (hmul.trans (by ring))
    have hmk_int : (m : ℤ) = n * (k : ℤ) := by exact_mod_cast hmk
    have hm_ne_k : m ≠ k := by
      rintro rfl
      have hcop := hm.2
      simp only [Nat.coprime_self] at hcop
      omega
    have hm_pos : (0 : ℤ) < m := by omega
    have hm_lt : (m : ℤ) < k := by omega
    have hk_pos : (0 : ℤ) < k := by omega
    rcases le_or_gt n 0 with hn0 | hn1
    · have hnonpos : n * (k : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn0 hk_pos.le
      omega
    · have hge : (k : ℤ) ≤ n * (k : ℤ) := le_mul_of_one_le_left hk_pos.le hn1
      omega
  have hgeom := geom_sum_mul ζ k
  rw [hζ_k, sub_self] at hgeom
  have hsum_range : ∑ s ∈ Finset.range k, ζ ^ s = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
  have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp), pow_zero] at hsum_range
  linear_combination hsum_range

/-- Exponential power sum reflection identity (`\eqref{g(p)f(q)}`, line 259 of `arXiv:2307.01889`,
citing Proposition 2.1 of Thomas and Namboothiri 2023): for $k \ge 3$, $q \ge 1$, and
$m \in (\mathbb{Z}/k\mathbb{Z})^\times$,
$$\sum_{s=1}^{k-1} s^q e^{-2\pi i m s / k} =
-k^q + \sum_{a=0}^{q-1} (-1)^{q - a} \binom{q}{a} k^a
\sum_{s=1}^{k-1} s^{q - a} e^{2\pi i m s / k}.$$ -/
theorem sum_pow_mul_cexp_neg_eq {k q m : ℕ} (hk : 3 ≤ k) (hq : 1 ≤ q)
    (hm : m ∈ coprimeResidues k) :
    ∑ s ∈ Finset.Icc 1 (k - 1),
        (s : ℂ) ^ q * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ))) =
      -(k : ℂ) ^ q +
        ∑ a ∈ Finset.Icc 0 (q - 1),
          (-1 : ℂ) ^ (q - a) * (Nat.choose q a : ℂ) * (k : ℂ) ^ a *
            ∑ s ∈ Finset.Icc 1 (k - 1),
              (s : ℂ) ^ (q - a) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)) := by
  have hreidx :
      ∑ s ∈ Finset.Icc 1 (k - 1),
          (s : ℂ) ^ q *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ))) =
        ∑ s ∈ Finset.Icc 1 (k - 1),
          ((k - s : ℕ) : ℂ) ^ q *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)) := by
    refine Finset.sum_bij (fun s _ ↦ k - s) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_Icc] at hs ⊢
      omega
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [Finset.mem_Icc] at hs₁ hs₂
      omega
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      refine ⟨k - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      rw [Nat.sub_sub_self (by omega : s ≤ k)]
      congr 1
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : -(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)) =
          2 * Real.pi * Complex.I * (m : ℂ) * ((k - s : ℕ) : ℂ) / (k : ℂ) +
            ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [Nat.cast_sub (by omega : s ≤ k)]
        push_cast
        field_simp
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hreidx]
  have hexpand (s : ℕ) (hs : s ∈ Finset.Icc 1 (k - 1)) :
      ((k - s : ℕ) : ℂ) ^ q =
        ∑ a ∈ Finset.range (q + 1),
          (-1 : ℂ) ^ (q - a) * (Nat.choose q a : ℂ) * (k : ℂ) ^ a * (s : ℂ) ^ (q - a) := by
    simp only [Finset.mem_Icc] at hs
    rw [Nat.cast_sub (by omega : s ≤ k), sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [neg_eq_neg_one_mul (s : ℂ), mul_pow]
    ring
  rw [Finset.sum_congr rfl fun s hs ↦ by rw [hexpand s hs]]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hrange : Finset.range (q + 1) = insert q (Finset.Icc 0 (q - 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  congr 1
  · simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, mul_one]
    simp_rw [← Finset.mul_sum]
    rw [sum_cexp_Icc_eq_neg_one hk hm]
    ring
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]

end ExponentialReflection

/-! ### 3. Bernoulli-binomial cancellations ($\Sigma_0$, $\Sigma'_0$, $\Sigma_1$, $\Sigma_2$) -/

section BernoulliBinomialCancellations

/-- Unified vanishing of the inner Bernoulli sum in $\Sigma_0$ ($N = 2h+1 \ge 3$, $M = 2h$) and
$\Sigma'_0$ ($N = 2h \ge 4$, $M = 2h - 2$):
$$\sum_{q_2 = 0}^{2\lfloor (N - 1)/2 \rfloor} \binom{N}{q_2} B_{q_2} = 0.$$ -/
theorem sum_choose_mul_bernoulli_Icc_even_bound {N : ℕ} (hN : 3 ≤ N) :
    ∑ q₂ ∈ Finset.Icc 0 (2 * ((N - 1) / 2)),
      (Nat.choose N q₂ : ℝ) * (bernoulli q₂ : ℝ) = 0 := by
  rcases Nat.even_or_odd N with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have hdiv : 2 * ((h + h - 1) / 2) = h + h - 2 := by omega
    rw [hdiv]
    have hfull := sum_choose_mul_bernoulli_Icc_pred (r := h + h) (by omega)
    have hsplit : Finset.Icc 0 (h + h - 1) =
        insert (h + h - 1) (Finset.Icc 0 (h + h - 2)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hfull
    have hbern_odd : bernoulli (h + h - 1) = 0 :=
      bernoulli_eq_zero_of_odd ⟨h - 1, by omega⟩ (by omega : 1 < h + h - 1)
    simp only [hbern_odd, Rat.cast_zero, mul_zero, zero_add] at hfull
    exact hfull
  · have hdiv : 2 * ((2 * h + 1 - 1) / 2) = 2 * h := by omega
    rw [hdiv]
    exact sum_choose_mul_bernoulli_Icc_pred (r := 2 * h + 1) (by omega)

/-- Core Bernoulli-binomial cancellation identity (Section 3.1, lines 371–392, following
Equation `(19)`, of `arXiv:2307.01889v1`): for any $N \ge 3$,
$M = 2\lfloor (N - 1)/2 \rfloor$, and any function $F : \mathbb{N} \to \mathbb{R}$,
$$\sum_{q_2 = 0}^{M} \sum_{a = 0}^{N - 1 - q_2}
(-1)^{q_2 + a + 1} \binom{N}{q_2} \binom{N - q_2}{a} B_{q_2} F(q_2 + a) +
\sum_{q_2 = 0}^{M} \binom{N}{q_2} B_{q_2} F(q_2) = 0.$$ -/
theorem bernoulli_binom_alternating_sum_eq_zero {N : ℕ} (hN : 3 ≤ N) (F : ℕ → ℝ) :
    (∑ q₂ ∈ Finset.Icc 0 (2 * ((N - 1) / 2)),
        ∑ a ∈ Finset.Icc 0 (N - 1 - q₂),
          (-1 : ℝ) ^ (q₂ + a + 1) * (Nat.choose N q₂ : ℝ) * (Nat.choose (N - q₂) a : ℝ) *
            (bernoulli q₂ : ℝ) * F (q₂ + a)) +
      (∑ q₂ ∈ Finset.Icc 0 (2 * ((N - 1) / 2)),
        (Nat.choose N q₂ : ℝ) * (bernoulli q₂ : ℝ) * F q₂) = 0 := by
  set M := 2 * ((N - 1) / 2)
  have hM_le : M ≤ N - 1 := by omega
  have hreidx1 :
      (∑ q₂ ∈ Finset.Icc 0 M,
          ∑ a ∈ Finset.Icc 0 (N - 1 - q₂),
            (-1 : ℝ) ^ (q₂ + a + 1) * (Nat.choose N q₂ : ℝ) * (Nat.choose (N - q₂) a : ℝ) *
              (bernoulli q₂ : ℝ) * F (q₂ + a)) =
        ∑ m ∈ Finset.Icc 0 (N - 1),
          (Nat.choose N m : ℝ) * F m *
            ((-1 : ℝ) ^ (m + 1) *
              ∑ q₂ ∈ Finset.Icc 0 (min m M), (Nat.choose m q₂ : ℝ) * (bernoulli q₂ : ℝ)) := by
    rw [Finset.sum_sigma']
    have hbij :
        ∑ p ∈ (Finset.Icc 0 M).sigma (fun q₂ ↦ Finset.Icc 0 (N - 1 - q₂)),
            (-1 : ℝ) ^ (p.1 + p.2 + 1) * (Nat.choose N p.1 : ℝ) *
              (Nat.choose (N - p.1) p.2 : ℝ) * (bernoulli p.1 : ℝ) * F (p.1 + p.2) =
          ∑ p ∈ (Finset.Icc 0 (N - 1)).sigma (fun m ↦ Finset.Icc 0 (min m M)),
            (-1 : ℝ) ^ (p.1 + 1) * (Nat.choose N p.2 : ℝ) *
              (Nat.choose (N - p.2) (p.1 - p.2) : ℝ) * (bernoulli p.2 : ℝ) * F p.1 := by
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
        omega
      · intro p₁ _ p₂ _ h
        have h1 : p₁.1 = p₂.1 := congrArg Sigma.snd h
        have h2 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst h
        have h2' : p₂.1 + p₁.2 = p₂.1 + p₂.2 := h1 ▸ h2
        exact Sigma.ext h1 (heq_of_eq (Nat.add_left_cancel h2'))
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, le_min_iff] at hp
        refine ⟨⟨p.2, p.1 - p.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc]
          omega
        · ext
          · dsimp only
            omega
          · rfl
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        have hsub : p.1 + p.2 - p.1 = p.2 := by omega
        rw [hsub]
    rw [hbij, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_Icc] at hm
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
    simp only [Finset.mem_Icc] at hq₂
    have hchoose : (Nat.choose N q₂ : ℝ) * (Nat.choose (N - q₂) (m - q₂) : ℝ) =
        (Nat.choose N m : ℝ) * (Nat.choose m q₂ : ℝ) := by
      exact_mod_cast (Nat.choose_mul (n := N) (by omega : q₂ ≤ m)).symm
    calc
      (-1 : ℝ) ^ (m + 1) * (Nat.choose N q₂ : ℝ) * (Nat.choose (N - q₂) (m - q₂) : ℝ) *
          (bernoulli q₂ : ℝ) * F m
        = (-1 : ℝ) ^ (m + 1) *
            ((Nat.choose N q₂ : ℝ) * (Nat.choose (N - q₂) (m - q₂) : ℝ)) *
            (bernoulli q₂ : ℝ) * F m := by ring
      _ = (-1 : ℝ) ^ (m + 1) *
            ((Nat.choose N m : ℝ) * (Nat.choose m q₂ : ℝ)) *
            (bernoulli q₂ : ℝ) * F m := by rw [hchoose]
      _ = (Nat.choose N m : ℝ) * F m *
            ((-1 : ℝ) ^ (m + 1) * ((Nat.choose m q₂ : ℝ) * (bernoulli q₂ : ℝ))) := by ring
  have hreidx2 :
      (∑ q₂ ∈ Finset.Icc 0 M, (Nat.choose N q₂ : ℝ) * (bernoulli q₂ : ℝ) * F q₂) =
        ∑ m ∈ Finset.Icc 0 (N - 1),
          (Nat.choose N m : ℝ) * F m * (if m ≤ M then (bernoulli m : ℝ) else 0) := by
    have hfilt : (Finset.Icc 0 (N - 1)).filter (fun m ↦ m ≤ M) = Finset.Icc 0 M := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  rw [hreidx1, hreidx2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  simp only [Finset.mem_Icc] at hm
  rw [← mul_add]
  suffices hzero :
      (-1 : ℝ) ^ (m + 1) *
          ∑ q₂ ∈ Finset.Icc 0 (min m M), (Nat.choose m q₂ : ℝ) * (bernoulli q₂ : ℝ) +
        (if m ≤ M then (bernoulli m : ℝ) else 0) = 0 by
    rw [hzero, mul_zero]
  by_cases hmM : m ≤ M
  · rw [ite_eq_left hmM, Nat.min_eq_left hmM]
    rcases eq_or_ne m 0 with rfl | hm0
    · norm_num [bernoulli_zero]
    · rcases eq_or_ne m 1 with rfl | hm1
      · have hIcc1 : Finset.Icc 0 1 = {0, 1} := by decide
        rw [hIcc1, Finset.sum_pair (by decide)]
        norm_num [bernoulli_zero, bernoulli_one]
      · have hm2 : 2 ≤ m := by omega
        have hIcc_m : Finset.Icc 0 m = insert m (Finset.Icc 0 (m - 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc_m, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          sum_choose_mul_bernoulli_Icc_pred hm2, add_zero]
        simp only [Nat.choose_self, Nat.cast_one, one_mul]
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have hm1_odd : (-1 : ℝ) ^ (t + t + 1) = -1 :=
            Odd.neg_one_pow ⟨t, by ring⟩
          rw [hm1_odd]
          ring
        · have hbern_odd : bernoulli (2 * t + 1) = 0 :=
            bernoulli_eq_zero_of_odd ⟨t, rfl⟩ (by omega : 1 < 2 * t + 1)
          simp [hbern_odd]
  · rw [ite_eq_right hmM, Nat.min_eq_right (by omega : M ≤ m), add_zero]
    have hm_eq : m = M + 1 := by omega
    have hm3 : 2 ≤ M + 1 := by omega
    have hbern_top := sum_choose_mul_bernoulli_Icc_pred (r := M + 1) hm3
    rw [Nat.add_sub_cancel] at hbern_top
    rw [hm_eq, hbern_top, mul_zero]

end BernoulliBinomialCancellations

/-! ### 4. Unified trigonometric contraction to $\Sigma_2$ and $\Sigma'_2$ -/

section UnifiedContraction

/-- Common parametric form of $\Sigma_2$ (`N = 2*h + 1, M = 2*h`) and $\Sigma'_2$
(`N = 2*h, M = 2*h - 2`). -/
noncomputable def sigma2Gen (k N M : ℕ) : ℝ :=
  ∑ q₁ ∈ Finset.Icc 0 M,
    ∑ q₂ ∈ Finset.Icc 0 M,
      ∑ j ∈ Finset.Icc 1 (N - q₁),
        ∑ s ∈ Finset.Icc 1 (N - q₂),
          ∑ α ∈ Finset.Icc 1 (N - q₁ - j + 1),
            (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
              (Nat.choose N q₁ : ℝ) * (Nat.choose N q₂ : ℝ) *
              (Nat.choose (N - q₁) j : ℝ) * (Nat.choose (N - q₂) s : ℝ) *
              (k : ℝ) ^ (-(2 * N : ℤ) + q₁ + q₂ + j + s) *
              (alkanCoeff (N - q₁ - j) α : ℝ) *
              ((∑ β ∈ (Finset.Icc 1 (N - q₂ - s + 1)).filter (fun β ↦ Even (α + β)),
                  ∑ c ∈ Finset.Icc 0 ((α + β) / 2),
                    ∑ d ∈ Finset.Icc 0 ((α + β - 2 * c) / 2),
                      (-1 : ℝ) ^ (c + d + (α + β) / 2) *
                        (alkanCoeff (N - q₂ - s) β : ℝ) *
                        (((α + β : ℕ) : ℝ) * ((α + β - c - 1).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                            ((α + β - 2 * c).factorial : ℝ))) *
                        (Nat.choose ((α + β - 2 * c) / 2) d : ℝ) *
                        sinPowSum k (α + β - 2 * d)) +
               (∑ β ∈ (Finset.Icc 1 (N - q₂ - s + 1)).filter (fun β ↦ ¬ Even (α + β)),
                  ∑ e ∈ Finset.Icc 0 ((α + β - 1) / 2),
                    ∑ f ∈ Finset.Icc 0 ((α + β - 2 * e - 1) / 2),
                      (-1 : ℝ) ^ (e + f + (α + β + 1) / 2) *
                        (alkanCoeff (N - q₂ - s) β : ℝ) *
                        (((α + β - e - 1).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) *
                            ((α + β - 2 * e - 1).factorial : ℝ))) *
                        (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℝ) *
                        sinPowSum k (α + β - 2 * f - 1)))

/-- Relation between `sigma2Odd k h` and `sigma2Gen k (2 * h + 1) (2 * h)`. -/
lemma sigma2Odd_eq_sigma2Gen (k h : ℕ) :
    sigma2Odd k h = sigma2Gen k (2 * h + 1) (2 * h) := by
  rw [sigma2Odd_def, sigma2Gen]
  refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [Finset.mem_Icc] at hj hs
  refine Finset.sum_congr (by congr 1; omega) fun α _ ↦ ?_
  have hexp : -(4 * (h : ℤ) + 2) + (q₁ : ℤ) + (q₂ : ℤ) + (j : ℤ) + (s : ℤ) =
      -(2 * ((2 * h + 1 : ℕ) : ℤ)) + (q₁ : ℤ) + (q₂ : ℤ) + (j : ℤ) + (s : ℤ) := by
    push_cast
    ring
  have hlim : 2 * h + 2 - q₂ - s = 2 * h + 1 - q₂ - s + 1 := by omega
  rw [hexp, hlim]

/-- Relation between `sigma2Even k h` and `sigma2Gen k (2 * h) (2 * h - 2)`. -/
lemma sigma2Even_eq_sigma2Gen (k h : ℕ) :
    sigma2Even k h = sigma2Gen k (2 * h) (2 * h - 2) := by
  rw [sigma2Even_def, sigma2Gen]
  refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hexp : -(4 * (h : ℤ)) + (q₁ : ℤ) + (q₂ : ℤ) + (j : ℤ) + (s : ℤ) =
      -(2 * ((2 * h : ℕ) : ℤ)) + (q₁ : ℤ) + (q₂ : ℤ) + (j : ℤ) + (s : ℤ) := by
    push_cast
    ring
  rw [hexp]

/-- Contraction of the double Bernoulli sum of $\mathrm{Re}\sum_{(m,k)=1} g(N - q_1) g(N - q_2)$
into `sigma2Gen k N M` via `sum_pow_mul_cexp_eq_sum_alkanCoeff` and Lemma 3.1's trigonometric
identities (`re_inv_cexp_sub_one_pow_of_even` and `re_inv_cexp_sub_one_pow_of_odd`). -/
theorem sum_bernoulli_re_exp_prod_eq_sigma2Gen {k N M : ℕ} (hk : 3 ≤ k) (hMN : M < N) :
    (∑ q₁ ∈ Finset.Icc 0 M,
        ∑ q₂ ∈ Finset.Icc 0 M,
          (bernoulli q₁ : ℝ) * (bernoulli q₂ : ℝ) *
            (Nat.choose N q₁ : ℝ) * (Nat.choose N q₂ : ℝ) *
            (1 / (k : ℝ) ^ (2 * N - q₁ - q₂)) *
            (∑ m ∈ coprimeResidues k,
              (∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ (N - q₁) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))) *
              (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (N - q₂) *
                Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))).re) =
      sigma2Gen k N M := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sigma2Gen]
  refine Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
  simp only [Finset.mem_Icc] at hq₁ hq₂
  have hp1 : 1 ≤ N - q₁ := by omega
  have hp2 : 1 ≤ N - q₂ := by omega
  have hterm_m (m : ℕ) (hm : m ∈ coprimeResidues k) :
      ((∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ (N - q₁) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (k : ℂ))) *
        (∑ s ∈ Finset.Icc 1 (k - 1), (s : ℂ) ^ (N - q₂) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (k : ℂ)))).re =
      ∑ j ∈ Finset.Icc 1 (N - q₁),
        ∑ s ∈ Finset.Icc 1 (N - q₂),
          ∑ α ∈ Finset.Icc 1 (N - q₁ - j + 1),
            ∑ β ∈ Finset.Icc 1 (N - q₂ - s + 1),
              (Nat.choose (N - q₁) j : ℝ) * (Nat.choose (N - q₂) s : ℝ) *
                (k : ℝ) ^ (j + s) *
                (alkanCoeff (N - q₁ - j) α : ℝ) * (alkanCoeff (N - q₂ - s) β : ℝ) *
                (1 / (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) - 1) ^
                  (α + β)).re := by
    rw [sum_pow_mul_cexp_eq_sum_alkanCoeff hk hm hp1, sum_pow_mul_cexp_eq_sum_alkanCoeff hk hm hp2]
    rw [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hpull :
        ((Nat.choose (N - q₁) j : ℂ) * (k : ℂ) ^ j *
            ∑ α ∈ Finset.Icc 1 (N - q₁ - j + 1),
              (alkanCoeff (N - q₁ - j) α : ℂ) *
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) - 1)⁻¹ ^ α) *
          ((Nat.choose (N - q₂) s : ℂ) * (k : ℂ) ^ s *
            ∑ β ∈ Finset.Icc 1 (N - q₂ - s + 1),
              (alkanCoeff (N - q₂ - s) β : ℂ) *
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) - 1)⁻¹ ^ β) =
          ((Nat.choose (N - q₁) j : ℂ) * (k : ℂ) ^ j *
            ((Nat.choose (N - q₂) s : ℂ) * (k : ℂ) ^ s)) *
          ((∑ α ∈ Finset.Icc 1 (N - q₁ - j + 1),
              (alkanCoeff (N - q₁ - j) α : ℂ) *
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) - 1)⁻¹ ^ α) *
            (∑ β ∈ Finset.Icc 1 (N - q₂ - s + 1),
              (alkanCoeff (N - q₂ - s) β : ℂ) *
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) - 1)⁻¹ ^ β)) := by
      ring
    rw [hpull, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) - 1
    have hreal_factor :
        (Nat.choose (N - q₁) j : ℂ) * (k : ℂ) ^ j *
            ((Nat.choose (N - q₂) s : ℂ) * (k : ℂ) ^ s) *
            ((alkanCoeff (N - q₁ - j) α : ℂ) * ζ⁻¹ ^ α *
              ((alkanCoeff (N - q₂ - s) β : ℂ) * ζ⁻¹ ^ β)) =
          (((Nat.choose (N - q₁) j : ℝ) * (Nat.choose (N - q₂) s : ℝ) *
              (k : ℝ) ^ (j + s) *
              (alkanCoeff (N - q₁ - j) α : ℝ) * (alkanCoeff (N - q₂ - s) β : ℝ) : ℝ) : ℂ) *
            (1 / ζ ^ (α + β)) := by
      rw [pow_add, pow_add]
      push_cast
      field_simp
      ring
    rw [hreal_factor, Complex.re_ofReal_mul]
  rw [Complex.re_sum, Finset.sum_congr rfl fun m hm ↦ hterm_m m hm]
  have hswap :
      (∑ m ∈ coprimeResidues k,
          ∑ j ∈ Finset.Icc 1 (N - q₁),
            ∑ s ∈ Finset.Icc 1 (N - q₂),
              ∑ α ∈ Finset.Icc 1 (N - q₁ - j + 1),
                ∑ β ∈ Finset.Icc 1 (N - q₂ - s + 1),
                  (Nat.choose (N - q₁) j : ℝ) * (Nat.choose (N - q₂) s : ℝ) *
                    (k : ℝ) ^ (j + s) *
                    (alkanCoeff (N - q₁ - j) α : ℝ) * (alkanCoeff (N - q₂ - s) β : ℝ) *
                    (1 / (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) - 1) ^
                      (α + β)).re) =
        ∑ j ∈ Finset.Icc 1 (N - q₁),
          ∑ s ∈ Finset.Icc 1 (N - q₂),
            ∑ α ∈ Finset.Icc 1 (N - q₁ - j + 1),
              (Nat.choose (N - q₁) j : ℝ) * (Nat.choose (N - q₂) s : ℝ) *
                (k : ℝ) ^ (j + s) * (alkanCoeff (N - q₁ - j) α : ℝ) *
                ((∑ β ∈ (Finset.Icc 1 (N - q₂ - s + 1)).filter (fun β ↦ Even (α + β)),
                    ∑ c ∈ Finset.Icc 0 ((α + β) / 2),
                      ∑ d ∈ Finset.Icc 0 ((α + β - 2 * c) / 2),
                        (-1 : ℝ) ^ (c + d + (α + β) / 2) *
                          (alkanCoeff (N - q₂ - s) β : ℝ) *
                          (((α + β : ℕ) : ℝ) * ((α + β - c - 1).factorial : ℝ) /
                            ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                              ((α + β - 2 * c).factorial : ℝ))) *
                          (Nat.choose ((α + β - 2 * c) / 2) d : ℝ) *
                          sinPowSum k (α + β - 2 * d)) +
                 (∑ β ∈ (Finset.Icc 1 (N - q₂ - s + 1)).filter (fun β ↦ ¬ Even (α + β)),
                    ∑ e ∈ Finset.Icc 0 ((α + β - 1) / 2),
                      ∑ f ∈ Finset.Icc 0 ((α + β - 2 * e - 1) / 2),
                        (-1 : ℝ) ^ (e + f + (α + β + 1) / 2) *
                          (alkanCoeff (N - q₂ - s) β : ℝ) *
                          (((α + β - e - 1).factorial : ℝ) /
                            ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) *
                              ((α + β - 2 * e - 1).factorial : ℝ))) *
                          (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℝ) *
                          sinPowSum k (α + β - 2 * f - 1))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    simp only [Finset.mem_Icc] at hα
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, mul_assoc]
    repeat rw [← Finset.mul_sum]
    congr 3
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N - q₂ - s + 1))
      (fun β ↦ Even (α + β))]
    congr 1
    congr 1
    · refine Finset.sum_congr (M := ℝ) rfl fun β hβ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hβ
      have hab_pos : 1 ≤ α + β := by omega
      have hre_m (m : ℕ) :
          (1 / (Complex.exp (2 * (↑Real.pi * (Complex.I * ↑m)) / ↑k) - 1) ^ (α + β)).re =
            ((Complex.exp (2 * Real.pi * Complex.I * m / k) - 1)⁻¹ ^ (α + β)).re := by
        simp_rw [← mul_assoc]
        rw [← one_div_pow, one_div]
      rw [Finset.sum_congr rfl fun m hm ↦
        (hre_m m).trans (re_inv_cexp_sub_one_pow_of_even hk hm hab_pos hβ.2)]
      rw [← Finset.mul_sum, Finset.sum_comm]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun c _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun d _ ↦ ?_
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum, sinPowSum_def]
      ring_nf
      congr 5
      refine Finset.sum_congr (M := ℝ) rfl fun x _ ↦ ?_
      congr 3
      ring
    · refine Finset.sum_congr (M := ℝ) rfl fun β hβ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hβ
      have hre_m (m : ℕ) :
          (1 / (Complex.exp (2 * (↑Real.pi * (Complex.I * ↑m)) / ↑k) - 1) ^ (α + β)).re =
            ((Complex.exp (2 * Real.pi * Complex.I * m / k) - 1)⁻¹ ^ (α + β)).re := by
        simp_rw [← mul_assoc]
        rw [← one_div_pow, one_div]
      rw [Finset.sum_congr rfl fun m hm ↦
        (hre_m m).trans (re_inv_cexp_sub_one_pow_of_odd hk hm hβ.2)]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun e _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun f _ ↦ ?_
      have hsub_e : α + β - 2 * e - 1 = α + β - 1 - 2 * e := by omega
      rw [hsub_e]
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum, sinPowSum_def]
      ring_nf
      congr 5
      refine Finset.sum_congr (M := ℝ) rfl fun x _ ↦ ?_
      congr 3
      ring
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hzpow : (k : ℝ) ^ (-(2 * (N : ℤ)) + (q₁ : ℤ) + (q₂ : ℤ) + (j : ℤ) + (s : ℤ)) =
      (1 / (k : ℝ) ^ (2 * N - q₁ - q₂)) * (k : ℝ) ^ (j + s) := by
    have hsplit : -(2 * (N : ℤ)) + (q₁ : ℤ) + (q₂ : ℤ) + (j : ℤ) + (s : ℤ) =
        ((j + s : ℕ) : ℤ) - ((2 * N - q₁ - q₂ : ℕ) : ℤ) := by
      have hle : q₁ + q₂ ≤ 2 * N := by omega
      rw [Nat.sub_sub, Nat.cast_sub hle]
      push_cast
      ring
    rw [hsplit, zpow_sub₀ hk_ne, zpow_natCast, zpow_natCast]
    ring
  rw [hzpow]
  ring

end UnifiedContraction

end Papers.arxiv_2307_01889
