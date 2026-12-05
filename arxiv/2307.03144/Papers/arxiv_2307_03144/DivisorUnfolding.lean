module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Klinger-Logan, Ksenia Fedosova,
   "Shifted convolution sums motivated by string theory", arXiv:2307.03144,
   https://arxiv.org/abs/2307.03144, DOI: https://doi.org/10.1016/j.jnt.2024.01.012. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.ShiftedDivisorConjectures
public import Papers.arxiv_2307_03144.Preliminaries

/-!
# Divisor Unfolding, Residue Regrouping, and Outer-Sum Split (`arXiv:2307.03144`, Section 3)

This module provides the shared summation-interchange infrastructure used in the proofs of both main
theorems of Ksenia Fedosova and Kim Klinger-Logan, *"Shifted convolution sums motivated by string
theory"* (`arXiv:2307.03144`, Section 3):

1. **Divisor unfolding bijection (`divisorUnfoldEquiv`)**: exact bijection between triples
   $(d, c, (a, b))$ with $d, c \in \mathbb{N}_+$ and $a d - b c = n$ ($a, b \neq 0$) and pairs
   $(n_1, n_2) \in \mathcal{S}_n$ equipped with positive divisors $d \mid |n_1|$ and $c \mid |n_2|$,
   together with unconditional quadruple summability and Fubini unfolding for any even-norm weight
   $w : \mathbb{Z} \to \mathbb{C}$ when $\mathrm{Re}(r_1) < -1$.
2. **Residue-class regrouping (`tsum_pnat_gcd_dvd_eq_sum_Icc_tsum`)**: exact decomposition
   $\sum_{c \ge 1,\ \gcd(c, d) \mid n} f(c) = \sum_{0 < c' \le d,\ \gcd(c', d) \mid n}
   \sum_{j = 0}^{\infty} f(c' + j d)$ (`\eqref{eq:regroupping}`).
3. **Divisor / non-divisor outer split (`tsum_pnat_eq_sum_divisors_add_not_dvd`)**: splitting an
   absolutely convergent sum over $d \in \mathbb{N}_+$ into the finite sum over $d \mid |n|$ plus
   the infinite sum over $d \nmid n$.
4. **Uniform shifted-lattice bound (`norm_div_gcd_zpow_mul_tsum_le`)**: the $c, d$-uniform bound
   $\bigl|(d / \gcd(c, d))^Q \sum_{m \in \mathbb{Z}} (m + u_{c, d})^Q\bigr| \le 1 + 2^{1 - Q}
   \zeta(-Q)$ for $d \nmid n$, $\gcd(c, d) \mid n$, and integer $Q \le -2$.

## Main declarations

- `Papers.«arxiv-2307.03144».divisorUnfoldEquiv`
- `Papers.«arxiv-2307.03144».summable_shiftedConv_and_unfold`
- `Papers.«arxiv-2307.03144».tsum_shiftedConv_eq_tsum_pnat_diophantineSum`
- `Papers.«arxiv-2307.03144».tsum_pnat_gcd_dvd_eq_sum_Icc_tsum`
- `Papers.«arxiv-2307.03144».tsum_pnat_eq_sum_divisors_add_not_dvd`
- `Papers.«arxiv-2307.03144».norm_div_gcd_zpow_mul_tsum_le`

## Source correspondence

- `Draft3.tex` (`arXiv:2307.03144`), Section 3.1 (`\eqref{eq:regroupping}`, factorization
  $n_1 = a d$, $n_2 = -b c$ in the proofs of Theorems 1.1 and 1.2).
-/

public section

namespace Papers.arxiv_2307_03144

open Complex Real Set Filter Finset ArithmeticFunction

/-! ### 1. Exact Divisor-Factorization Bijection and Fubini Unfolding -/

private lemma sigma_ext_divisors {n : ℤ} {p₁ p₂ : ShiftedConvPair n} {d₁ d₂ c₁ c₂ : ℕ+}
    {hd₁ : (d₁ : ℕ) ∣ p₁.fst.natAbs} {hd₂ : (d₂ : ℕ) ∣ p₂.fst.natAbs}
    {hc₁ : (c₁ : ℕ) ∣ p₁.snd.natAbs} {hc₂ : (c₂ : ℕ) ∣ p₂.snd.natAbs}
    (hp : p₁ = p₂) (hd : d₁ = d₂) (hc : c₁ = c₂) :
    (⟨p₁, ⟨d₁, hd₁⟩, ⟨c₁, hc₁⟩⟩ : Σ p : ShiftedConvPair n,
        {d : ℕ+ // (d : ℕ) ∣ p.fst.natAbs} × {c : ℕ+ // (c : ℕ) ∣ p.snd.natAbs}) =
      ⟨p₂, ⟨d₂, hd₂⟩, ⟨c₂, hc₂⟩⟩ := by
  subst hp hd hc; rfl

/-- Exact bijection between unfolded triples `⟨d, c, (a, b)⟩` (`d, c : ℕ+`, `a d - b c = n`,
`a, b ≠ 0`) and shifted-convolution pairs `(n₁, n₂) ∈ ShiftedConvPair n` paired with positive
divisors `d ∣ |n₁|` and `c ∣ |n₂|`. -/
def divisorUnfoldEquiv (n : ℤ) :
    (Σ (d : ℕ+) (c : ℕ+), DiophantinePair n (c : ℕ) (d : ℕ)) ≃
      Σ p : ShiftedConvPair n,
        {d : ℕ+ // (d : ℕ) ∣ p.fst.natAbs} × {c : ℕ+ // (c : ℕ) ∣ p.snd.natAbs} where
  toFun x :=
    let d := x.1
    let c := x.2.1
    let q := x.2.2
    let p : ShiftedConvPair n :=
      ⟨q.a * (d : ℤ), -(q.b * (c : ℤ)),
        mul_ne_zero q.a_ne_zero (Nat.cast_ne_zero.mpr d.ne_zero),
        neg_ne_zero.mpr (mul_ne_zero q.b_ne_zero (Nat.cast_ne_zero.mpr c.ne_zero)),
        by linear_combination q.eq_n⟩
    have hd : (d : ℕ) ∣ p.fst.natAbs := by
      change (d : ℕ) ∣ (q.a * (d : ℤ)).natAbs
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left _ _
    have hc : (c : ℕ) ∣ p.snd.natAbs := by
      change (c : ℕ) ∣ (-(q.b * (c : ℤ))).natAbs
      rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left _ _
    ⟨p, ⟨d, hd⟩, ⟨c, hc⟩⟩
  invFun y :=
    let p := y.1
    let d := y.2.1.1
    let hd := y.2.1.2
    let c := y.2.2.1
    let hc := y.2.2.2
    have hdZ : ((d : ℕ) : ℤ) ∣ p.fst := Int.ofNat_dvd_left.mpr hd
    have hcZ : ((c : ℕ) : ℤ) ∣ p.snd := Int.ofNat_dvd_left.mpr hc
    let a : ℤ := p.fst / ((d : ℕ) : ℤ)
    let b : ℤ := -(p.snd / ((c : ℕ) : ℤ))
    have had : a * ((d : ℕ) : ℤ) = p.fst := Int.ediv_mul_cancel hdZ
    have hbc : b * ((c : ℕ) : ℤ) = -p.snd := by
      dsimp only [b]; rw [neg_mul, Int.ediv_mul_cancel hcZ]
    have ha : a ≠ 0 := fun h ↦ p.fst_ne_zero (by rw [← had, h, zero_mul])
    have hb : b ≠ 0 := fun h ↦ p.snd_ne_zero (by
      have : -p.snd = 0 := by rw [← hbc, h, zero_mul]
      exact neg_eq_zero.mp this)
    ⟨d, c, ⟨a, b, ha, hb, by linear_combination had - hbc + p.add_eq⟩⟩
  left_inv x := by
    rcases x with ⟨d, c, q⟩
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    ext
    · exact Int.mul_ediv_cancel q.a (Nat.cast_ne_zero.mpr d.ne_zero)
    · dsimp only
      rw [Int.neg_ediv_of_dvd ⟨q.b, by ring⟩,
        Int.mul_ediv_cancel q.b (Nat.cast_ne_zero.mpr c.ne_zero), neg_neg]
  right_inv y := by
    rcases y with ⟨p, ⟨d, hd⟩, ⟨c, hc⟩⟩
    have hdZ : ((d : ℕ) : ℤ) ∣ p.fst := Int.ofNat_dvd_left.mpr hd
    have hcZ : ((c : ℕ) : ℤ) ∣ p.snd := Int.ofNat_dvd_left.mpr hc
    dsimp only
    refine sigma_ext_divisors ?_ rfl rfl
    ext
    · exact Int.ediv_mul_cancel hdZ
    · dsimp only; rw [neg_mul, neg_neg, Int.ediv_mul_cancel hcZ]

private lemma summable_pnat_rpow_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Summable (fun d : ℕ+ ↦ ((d : ℕ) : ℝ) ^ α) := by
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ α) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < -α))
  exact summable_pnat_iff_summable_nat.mpr (h1.congr fun n ↦ rfl) |>.congr fun d ↦ rfl

private lemma norm_intSigma_le_tsum_pnat {r₁ : ℂ} (hr₁ : r₁.re < -1) (m : ℤ) :
    ‖intSigma r₁ m‖ ≤ ∑' d : ℕ+, ((d : ℕ) : ℝ) ^ r₁.re := by
  rw [intSigma_eq_sum_divisors]
  calc
    ‖∑ d ∈ m.natAbs.divisors, (d : ℂ) ^ r₁‖
      ≤ ∑ d ∈ m.natAbs.divisors, ‖(d : ℂ) ^ r₁‖ := norm_sum_le _ _
    _ = ∑ d ∈ m.natAbs.divisors, ((d : ℕ) : ℝ) ^ r₁.re := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        exact Complex.norm_natCast_cpow_of_pos (Nat.pos_of_mem_divisors hd) r₁
    _ ≤ ∑' d : ℕ+, ((d : ℕ) : ℝ) ^ r₁.re := by
        let fS : m.natAbs.divisors → ℕ+ := fun x ↦ ⟨x.1, Nat.pos_of_mem_divisors x.2⟩
        let S : Finset ℕ+ := m.natAbs.divisors.attach.map
          ⟨fS, fun _ _ h ↦ Subtype.ext (congrArg (fun u : ℕ+ ↦ (u : ℕ)) h)⟩
        have hsum : ∑ d ∈ m.natAbs.divisors, ((d : ℕ) : ℝ) ^ r₁.re =
            ∑ d ∈ S, ((d : ℕ) : ℝ) ^ r₁.re := by
          simp only [S, Finset.sum_map]
          exact (Finset.sum_attach m.natAbs.divisors fun d ↦ ((d : ℕ) : ℝ) ^ r₁.re).symm
        rw [hsum]
        exact (summable_pnat_rpow_of_lt_neg_one hr₁).sum_le_tsum S fun d _ ↦
          Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma norm_divisor_fiber_sum {n : ℤ} (r₁ r₂ : ℂ) (w : ℤ → ℂ) (p : ShiftedConvPair n) :
    (∑' y : {d : ℕ+ // (d : ℕ) ∣ p.fst.natAbs} × {c : ℕ+ // (c : ℕ) ∣ p.snd.natAbs},
        ‖((y.1.1 : ℕ) : ℂ) ^ r₁ * ((y.2.1 : ℕ) : ℂ) ^ r₂ * w p.snd‖) =
      (∑ d ∈ p.fst.natAbs.divisors, ((d : ℕ) : ℝ) ^ r₁.re) *
        (∑ c ∈ p.snd.natAbs.divisors, ((c : ℕ) : ℝ) ^ r₂.re) * ‖w p.snd‖ := by
  have hfin1 : Finite {d : ℕ+ // (d : ℕ) ∣ p.fst.natAbs} := by
    refine Finite.of_injective (fun x : {d : ℕ+ // (d : ℕ) ∣ p.fst.natAbs} ↦
      (⟨(x.1 : ℕ), Nat.mem_divisors.mpr ⟨x.2, Int.natAbs_ne_zero.mpr p.fst_ne_zero⟩⟩ :
        p.fst.natAbs.divisors)) fun x y h ↦ ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun u : p.fst.natAbs.divisors ↦ u.1) h))
  have hfin2 : Finite {c : ℕ+ // (c : ℕ) ∣ p.snd.natAbs} := by
    refine Finite.of_injective (fun x : {c : ℕ+ // (c : ℕ) ∣ p.snd.natAbs} ↦
      (⟨(x.1 : ℕ), Nat.mem_divisors.mpr ⟨x.2, Int.natAbs_ne_zero.mpr p.snd_ne_zero⟩⟩ :
        p.snd.natAbs.divisors)) fun x y h ↦ ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun u : p.snd.natAbs.divisors ↦ u.1) h))
  let e1 : {d : ℕ+ // (d : ℕ) ∣ p.fst.natAbs} ≃ p.fst.natAbs.divisors :=
    { toFun := fun x ↦ ⟨(x.1 : ℕ), Nat.mem_divisors.mpr ⟨x.2, Int.natAbs_ne_zero.mpr p.fst_ne_zero⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, Nat.pos_of_mem_divisors x.2⟩, Nat.dvd_of_mem_divisors x.2⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun x ↦ Subtype.ext rfl }
  let e2 : {c : ℕ+ // (c : ℕ) ∣ p.snd.natAbs} ≃ p.snd.natAbs.divisors :=
    { toFun := fun x ↦ ⟨(x.1 : ℕ), Nat.mem_divisors.mpr ⟨x.2, Int.natAbs_ne_zero.mpr p.snd_ne_zero⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, Nat.pos_of_mem_divisors x.2⟩, Nat.dvd_of_mem_divisors x.2⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun x ↦ Subtype.ext rfl }
  rw [← (Equiv.prodCongr e1 e2).symm.tsum_eq]
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, norm_mul, e1, e2,
    Equiv.coe_fn_symm_mk, PNat.mk_coe]
  have hterm : ∀ (x : p.fst.natAbs.divisors) (y : p.snd.natAbs.divisors),
      ‖((x.1 : ℕ) : ℂ) ^ r₁‖ * ‖((y.1 : ℕ) : ℂ) ^ r₂‖ * ‖w p.snd‖ =
        ((x.1 : ℕ) : ℝ) ^ r₁.re * ((y.1 : ℕ) : ℝ) ^ r₂.re * ‖w p.snd‖ := fun x y ↦ by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_mem_divisors x.2),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_mem_divisors y.2)]
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  have hinner : ∀ x : p.fst.natAbs.divisors,
      ∑ y : p.snd.natAbs.divisors, ((x.1 : ℕ) : ℝ) ^ r₁.re * ((y.1 : ℕ) : ℝ) ^ r₂.re =
        ((x.1 : ℕ) : ℝ) ^ r₁.re * ∑ c ∈ p.snd.natAbs.divisors, ((c : ℕ) : ℝ) ^ r₂.re := fun x ↦ by
    rw [← Finset.mul_sum, Finset.sum_coe_sort p.snd.natAbs.divisors (fun c ↦ ((c : ℕ) : ℝ) ^ r₂.re)]
  simp_rw [hinner, ← Finset.sum_mul]
  rw [Finset.sum_coe_sort p.fst.natAbs.divisors (fun d ↦ ((d : ℕ) : ℝ) ^ r₁.re)]

private lemma sigma_ext_dvd {k₁ k₂ c₁ c₂ : ℕ+} {h₁ : (c₁ : ℕ) ∣ (k₁ : ℕ)} {h₂ : (c₂ : ℕ) ∣ (k₂ : ℕ)}
    (hk : k₁ = k₂) (hc : c₁ = c₂) :
    (⟨k₁, ⟨c₁, h₁⟩⟩ : Σ k : ℕ+, {c : ℕ+ // (c : ℕ) ∣ (k : ℕ)}) = ⟨k₂, ⟨c₂, h₂⟩⟩ := by
  subst hk hc; rfl

/-- Quadruple summability and exact divisor-unfolding identity for any weight `w : ℤ → ℂ` with
`‖w (-k)‖ = ‖w k‖` when `r₁.re < -1` and `∑_{c, b ≥ 1} c^{r₂.re} ‖w(b c)‖ < ∞`. -/
theorem summable_shiftedConv_and_unfold {n : ℤ} {r₁ r₂ : ℂ} (hr₁ : r₁.re < -1)
    {w : ℤ → ℂ} (hw_even : ∀ k : ℤ, ‖w (-k)‖ = ‖w k‖)
    (hw_sum : Summable (fun x : ℕ+ × ℕ+ ↦
      ((x.1 : ℕ) : ℝ) ^ r₂.re * ‖w (((x.2 : ℕ) : ℤ) * ((x.1 : ℕ) : ℤ))‖)) :
    Summable (fun x : Σ (d : ℕ+) (c : ℕ+), DiophantinePair n (c : ℕ) (d : ℕ) ↦
      ((x.1 : ℕ) : ℂ) ^ r₁ * ((x.2.1 : ℕ) : ℂ) ^ r₂ *
        w (-(x.2.2.b * ((x.2.1 : ℕ) : ℤ)))) ∧
    Summable (fun p : ShiftedConvPair n ↦
      intSigma r₁ p.fst * intSigma r₂ p.snd * w p.snd) := by
  let F : (Σ (d : ℕ+) (c : ℕ+), DiophantinePair n (c : ℕ) (d : ℕ)) → ℂ := fun x ↦
    ((x.1 : ℕ) : ℂ) ^ r₁ * ((x.2.1 : ℕ) : ℂ) ^ r₂ * w (-(x.2.2.b * ((x.2.1 : ℕ) : ℤ)))
  let G : (Σ p : ShiftedConvPair n,
      {d : ℕ+ // (d : ℕ) ∣ p.fst.natAbs} × {c : ℕ+ // (c : ℕ) ∣ p.snd.natAbs}) → ℂ := fun y ↦
    ((y.2.1.1 : ℕ) : ℂ) ^ r₁ * ((y.2.2.1 : ℕ) : ℂ) ^ r₂ * w y.1.snd
  have hFG : ∀ x, F x = G (divisorUnfoldEquiv n x) := fun _ ↦ rfl
  let Z : ℝ := ∑' d : ℕ+, ((d : ℕ) : ℝ) ^ r₁.re
  have hZ_nonneg : 0 ≤ Z := tsum_nonneg fun d ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hG_norm : Summable (fun y ↦ ‖G y‖) := by
    have hfiber : ∀ p : ShiftedConvPair n, Summable (fun z ↦ ‖G ⟨p, z⟩‖) := fun p ↦ by
      have : Finite {d : ℕ+ // (d : ℕ) ∣ p.fst.natAbs} :=
        Finite.of_injective (fun x : {d : ℕ+ // (d : ℕ) ∣ p.fst.natAbs} ↦
          (⟨(x.1 : ℕ), Nat.mem_divisors.mpr ⟨x.2, Int.natAbs_ne_zero.mpr p.fst_ne_zero⟩⟩ :
            p.fst.natAbs.divisors)) fun x y h ↦
              Subtype.ext (Subtype.ext (congrArg (fun u : p.fst.natAbs.divisors ↦ u.1) h))
      have : Finite {c : ℕ+ // (c : ℕ) ∣ p.snd.natAbs} :=
        Finite.of_injective (fun x : {c : ℕ+ // (c : ℕ) ∣ p.snd.natAbs} ↦
          (⟨(x.1 : ℕ), Nat.mem_divisors.mpr ⟨x.2, Int.natAbs_ne_zero.mpr p.snd_ne_zero⟩⟩ :
            p.snd.natAbs.divisors)) fun x y h ↦
              Subtype.ext (Subtype.ext (congrArg (fun u : p.snd.natAbs.divisors ↦ u.1) h))
      exact Summable.of_finite
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨hfiber, ?_⟩
    have htsum_eq : (fun p : ShiftedConvPair n ↦ ∑' z, ‖G ⟨p, z⟩‖) = fun p ↦
        (∑ d ∈ p.fst.natAbs.divisors, ((d : ℕ) : ℝ) ^ r₁.re) *
          (∑ c ∈ p.snd.natAbs.divisors, ((c : ℕ) : ℝ) ^ r₂.re) * ‖w p.snd‖ :=
      funext fun p ↦ norm_divisor_fiber_sum r₁ r₂ w p
    rw [htsum_eq]
    have hsigma2_sum : Summable (fun p : ShiftedConvPair n ↦
        (∑ c ∈ p.snd.natAbs.divisors, ((c : ℕ) : ℝ) ^ r₂.re) * ‖w p.snd‖) := by
      let H : (Σ k : ℕ+, {c : ℕ+ // (c : ℕ) ∣ (k : ℕ)}) → ℝ := fun u ↦
        ((u.2.1 : ℕ) : ℝ) ^ r₂.re * ‖w ((u.1 : ℕ) : ℤ)‖
      let eH : (ℕ+ × ℕ+) ≃ Σ k : ℕ+, {c : ℕ+ // (c : ℕ) ∣ (k : ℕ)} :=
        { toFun := fun x ↦ ⟨x.2 * x.1, ⟨x.1, dvd_mul_left _ _⟩⟩
          invFun := fun u ↦ ⟨u.2.1, ⟨(u.1 : ℕ) / (u.2.1 : ℕ),
            Nat.div_pos (Nat.le_of_dvd u.1.pos u.2.2) u.2.1.pos⟩⟩
          left_inv := fun ⟨c, b⟩ ↦ Prod.ext rfl (Subtype.ext (Nat.mul_div_cancel b.1 c.pos))
          right_inv := fun ⟨k, ⟨c, hc⟩⟩ ↦ by
            let q : ℕ+ := ⟨(k : ℕ) / (c : ℕ), Nat.div_pos (Nat.le_of_dvd k.pos hc) c.pos⟩
            have hmul : q * c = k := Subtype.ext (Nat.div_mul_cancel hc)
            exact sigma_ext_dvd hmul rfl }
      have hH : Summable H := by
        rw [← eH.summable_iff]
        exact hw_sum.congr fun ⟨c, b⟩ ↦ by
          simp [H, eH, Nat.cast_mul, mul_comm]
      have hnat : Summable (fun k : ℕ+ ↦
          (∑ c ∈ (k : ℕ).divisors, ((c : ℕ) : ℝ) ^ r₂.re) * ‖w ((k : ℕ) : ℤ)‖) := by
        have hsig := (summable_sigma_of_nonneg (fun u ↦ by
          dsimp only [H]; exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (norm_nonneg _))).mp hH
        refine hsig.2.congr fun k ↦ ?_
        let ek : {c : ℕ+ // (c : ℕ) ∣ (k : ℕ)} ≃ (k : ℕ).divisors :=
          { toFun := fun x ↦ ⟨(x.1 : ℕ), Nat.mem_divisors.mpr ⟨x.2, k.ne_zero⟩⟩
            invFun := fun x ↦ ⟨⟨x.1, Nat.pos_of_mem_divisors x.2⟩, Nat.dvd_of_mem_divisors x.2⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext rfl }
        rw [← ek.symm.tsum_eq, tsum_fintype]
        simp only [H, ek, Equiv.coe_fn_symm_mk, PNat.mk_coe, ← Finset.sum_mul]
        rw [Finset.sum_coe_sort (k : ℕ).divisors (fun c ↦ ((c : ℕ) : ℝ) ^ r₂.re)]
      let ι : ShiftedConvPair n → Bool × ℕ+ := fun p ↦
        (decide (0 < p.snd), ⟨p.snd.natAbs, Int.natAbs_pos.mpr p.snd_ne_zero⟩)
      have hι : Function.Injective ι := by
        intro p q h
        have hsign : decide (0 < p.snd) = decide (0 < q.snd) := congrArg Prod.fst h
        have habs : p.snd.natAbs = q.snd.natAbs := congrArg (fun x ↦ (x.2 : ℕ)) h
        have hsnd : p.snd = q.snd := by
          rcases lt_or_gt_of_ne p.snd_ne_zero with hp | hp <;>
            rcases lt_or_gt_of_ne q.snd_ne_zero with hq | hq
          · omega
          · simp [not_lt.mpr hp.le, hq] at hsign
          · simp [hp, not_lt.mpr hq.le] at hsign
          · omega
        exact ShiftedConvPair.ext_snd hsnd
      have hprod : Summable (fun x : Bool × ℕ+ ↦
          (∑ c ∈ (x.2 : ℕ).divisors, ((c : ℕ) : ℝ) ^ r₂.re) * ‖w ((x.2 : ℕ) : ℤ)‖) :=
        (summable_prod_of_nonneg (fun _ ↦ mul_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (norm_nonneg _))).mpr ⟨fun _ ↦ hnat, Summable.of_finite⟩
      exact (hprod.comp_injective hι).congr fun p ↦ by
        dsimp only [Function.comp_def, ι, PNat.mk_coe]
        congr 1
        rcases Int.natAbs_eq p.snd with hpos | hneg
        · rw [← hpos]
        · rw [← hw_even ((p.snd.natAbs : ℕ) : ℤ), ← hneg]
    refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (norm_nonneg _)) (fun p ↦ ?_) (hsigma2_sum.mul_left Z)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _))
    let fS : p.fst.natAbs.divisors → ℕ+ := fun x ↦ ⟨x.1, Nat.pos_of_mem_divisors x.2⟩
    let S : Finset ℕ+ := p.fst.natAbs.divisors.attach.map
      ⟨fS, fun _ _ h ↦ Subtype.ext (congrArg (fun u : ℕ+ ↦ (u : ℕ)) h)⟩
    have hsum : ∑ d ∈ p.fst.natAbs.divisors, ((d : ℕ) : ℝ) ^ r₁.re =
        ∑ d ∈ S, ((d : ℕ) : ℝ) ^ r₁.re := by
      simp only [S, Finset.sum_map]
      exact (Finset.sum_attach p.fst.natAbs.divisors fun d ↦ ((d : ℕ) : ℝ) ^ r₁.re).symm
    rw [hsum]
    exact (summable_pnat_rpow_of_lt_neg_one hr₁).sum_le_tsum S fun d _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hG : Summable G := hG_norm.of_norm
  have hF : Summable F := by
    have : F = G ∘ divisorUnfoldEquiv n := funext hFG
    rw [this]; exact (divisorUnfoldEquiv n).summable_iff.mpr hG
  have hP : Summable (fun p : ShiftedConvPair n ↦
      intSigma r₁ p.fst * intSigma r₂ p.snd * w p.snd) := by
    have houter : Summable (fun p : ShiftedConvPair n ↦
        (∑ d ∈ p.fst.natAbs.divisors, ((d : ℕ) : ℝ) ^ r₁.re) *
          (∑ c ∈ p.snd.natAbs.divisors, ((c : ℕ) : ℝ) ^ r₂.re) * ‖w p.snd‖) := by
      have hsig := (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mp hG_norm
      exact hsig.2.congr fun p ↦ norm_divisor_fiber_sum r₁ r₂ w p
    refine Summable.of_norm_bounded houter fun p ↦ ?_
    rw [norm_mul, norm_mul, intSigma_eq_sum_divisors, intSigma_eq_sum_divisors]
    have h1 : ‖∑ d ∈ p.fst.natAbs.divisors, (d : ℂ) ^ r₁‖ ≤
        ∑ d ∈ p.fst.natAbs.divisors, ((d : ℕ) : ℝ) ^ r₁.re := by
      calc ‖∑ d ∈ p.fst.natAbs.divisors, (d : ℂ) ^ r₁‖
          ≤ ∑ d ∈ p.fst.natAbs.divisors, ‖(d : ℂ) ^ r₁‖ := norm_sum_le _ _
        _ = ∑ d ∈ p.fst.natAbs.divisors, ((d : ℕ) : ℝ) ^ r₁.re :=
            Finset.sum_congr rfl fun d hd ↦
              Complex.norm_natCast_cpow_of_pos (Nat.pos_of_mem_divisors hd) r₁
    have h2 : ‖∑ c ∈ p.snd.natAbs.divisors, (c : ℂ) ^ r₂‖ ≤
        ∑ c ∈ p.snd.natAbs.divisors, ((c : ℕ) : ℝ) ^ r₂.re := by
      calc ‖∑ c ∈ p.snd.natAbs.divisors, (c : ℂ) ^ r₂‖
          ≤ ∑ c ∈ p.snd.natAbs.divisors, ‖(c : ℂ) ^ r₂‖ := norm_sum_le _ _
        _ = ∑ c ∈ p.snd.natAbs.divisors, ((c : ℕ) : ℝ) ^ r₂.re :=
            Finset.sum_congr rfl fun c hc ↦
              Complex.norm_natCast_cpow_of_pos (Nat.pos_of_mem_divisors hc) r₂
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (norm_nonneg _)
  exact ⟨hF, hP⟩

/-- Exact Fubini unfolding of a shifted divisor convolution sum into an iterated sum over `d : ℕ+`,
`c : ℕ+`, and `diophantineSum n c d`. -/
theorem tsum_shiftedConv_eq_tsum_pnat_diophantineSum {n : ℤ} {r₁ r₂ : ℂ} (hr₁ : r₁.re < -1)
    {w : ℤ → ℂ} (hw_even : ∀ k : ℤ, ‖w (-k)‖ = ‖w k‖)
    (hw_sum : Summable (fun x : ℕ+ × ℕ+ ↦
      ((x.1 : ℕ) : ℝ) ^ r₂.re * ‖w (((x.2 : ℕ) : ℤ) * ((x.1 : ℕ) : ℤ))‖)) :
    (∑' p : ShiftedConvPair n, intSigma r₁ p.fst * intSigma r₂ p.snd * w p.snd) =
      ∑' d : ℕ+, ((d : ℕ) : ℂ) ^ r₁ *
        ∑' c : ℕ+, ((c : ℕ) : ℂ) ^ r₂ * diophantineSum n (c : ℕ) (d : ℕ) (fun k ↦ w (-k)) := by
  have hF : Summable (fun x : Σ (d : ℕ+) (c : ℕ+), DiophantinePair n (c : ℕ) (d : ℕ) ↦
      ((x.1 : ℕ) : ℂ) ^ r₁ * ((x.2.1 : ℕ) : ℂ) ^ r₂ * w (-(x.2.2.b * ((x.2.1 : ℕ) : ℤ)))) :=
    (summable_shiftedConv_and_unfold hr₁ hw_even hw_sum).1
  let G : (Σ p : ShiftedConvPair n,
      {d : ℕ+ // (d : ℕ) ∣ p.fst.natAbs} × {c : ℕ+ // (c : ℕ) ∣ p.snd.natAbs}) → ℂ := fun y ↦
    ((y.2.1.1 : ℕ) : ℂ) ^ r₁ * ((y.2.2.1 : ℕ) : ℂ) ^ r₂ * w y.1.snd
  have hG : Summable G := (divisorUnfoldEquiv n).summable_iff.mp hF
  have hleft : (∑' p : ShiftedConvPair n, intSigma r₁ p.fst * intSigma r₂ p.snd * w p.snd) =
      ∑' y, G y := by
    rw [hG.tsum_sigma' (fun p ↦ hG.sigma_factor p)]
    refine tsum_congr fun p ↦ ?_
    let e1 : {d : ℕ+ // (d : ℕ) ∣ p.fst.natAbs} ≃ p.fst.natAbs.divisors :=
      { toFun := fun x ↦
          ⟨(x.1 : ℕ), Nat.mem_divisors.mpr ⟨x.2, Int.natAbs_ne_zero.mpr p.fst_ne_zero⟩⟩
        invFun := fun x ↦ ⟨⟨x.1, Nat.pos_of_mem_divisors x.2⟩, Nat.dvd_of_mem_divisors x.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    let e2 : {c : ℕ+ // (c : ℕ) ∣ p.snd.natAbs} ≃ p.snd.natAbs.divisors :=
      { toFun := fun x ↦
          ⟨(x.1 : ℕ), Nat.mem_divisors.mpr ⟨x.2, Int.natAbs_ne_zero.mpr p.snd_ne_zero⟩⟩
        invFun := fun x ↦ ⟨⟨x.1, Nat.pos_of_mem_divisors x.2⟩, Nat.dvd_of_mem_divisors x.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← (Equiv.prodCongr e1 e2).symm.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
    simp only [G, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, e1, e2,
      Equiv.coe_fn_symm_mk, PNat.mk_coe, intSigma_eq_sum_divisors]
    have hinner : ∀ x : p.fst.natAbs.divisors,
        ∑ y : p.snd.natAbs.divisors, ((x.1 : ℕ) : ℂ) ^ r₁ * ((y.1 : ℕ) : ℂ) ^ r₂ * w p.snd =
          ((x.1 : ℕ) : ℂ) ^ r₁ * (∑ c ∈ p.snd.natAbs.divisors, (c : ℂ) ^ r₂) * w p.snd :=
      fun x ↦ by
        rw [← Finset.sum_mul, ← Finset.mul_sum,
          Finset.sum_coe_sort p.snd.natAbs.divisors (fun c ↦ ((c : ℕ) : ℂ) ^ r₂)]
    simp_rw [hinner, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort p.fst.natAbs.divisors (fun d ↦ ((d : ℕ) : ℂ) ^ r₁)]
  rw [hleft, ← (divisorUnfoldEquiv n).tsum_eq]
  change (∑' x : Σ (d : ℕ+) (c : ℕ+), DiophantinePair n (c : ℕ) (d : ℕ),
      ((x.1 : ℕ) : ℂ) ^ r₁ * ((x.2.1 : ℕ) : ℂ) ^ r₂ * w (-(x.2.2.b * ((x.2.1 : ℕ) : ℤ)))) = _
  rw [hF.tsum_sigma' (fun d ↦ hF.sigma_factor d)]
  refine tsum_congr fun d ↦ ?_
  have hFd : Summable (fun y : Σ c : ℕ+, DiophantinePair n (c : ℕ) (d : ℕ) ↦
      ((d : ℕ) : ℂ) ^ r₁ * ((y.1 : ℕ) : ℂ) ^ r₂ * w (-(y.2.b * ((y.1 : ℕ) : ℤ)))) :=
    hF.sigma_factor d
  rw [hFd.tsum_sigma' (fun c ↦ hFd.sigma_factor c)]
  rw [← tsum_mul_left]
  refine tsum_congr fun c ↦ ?_
  rw [diophantineSum_def, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun p ↦ by ring

/-! ### 2. Residue-Class Regrouping and Outer-Sum Splitting -/

/-- Residue-class regrouping `\eqref{eq:regroupping}`: for `0 < d` and any `f : ℕ → ℂ` summable on
`ℕ+`, summing `f c` over `c : ℕ+` with `(Nat.gcd c d : ℤ) ∣ n` equals the finite sum over
`c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n)` of `∑' j : ℕ, f (c' + j * d)`. -/
theorem tsum_pnat_gcd_dvd_eq_sum_Icc_tsum {n : ℤ} {d : ℕ} (hd : 0 < d) {f : ℕ → ℂ}
    (hf : Summable (fun c : ℕ+ ↦ f (c : ℕ))) :
    (∑' c : ℕ+, if ((Nat.gcd (c : ℕ) d : ℤ) ∣ n) then f (c : ℕ) else 0) =
      ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
        ∑' j : ℕ, f (c' + j * d) := by
  let g : ℕ+ → ℂ := fun c ↦ if ((Nat.gcd (c : ℕ) d : ℤ) ∣ n) then f (c : ℕ) else 0
  have hg : Summable g := by
    have hsub := hf.subtype (fun c : ℕ+ ↦ (Nat.gcd (c : ℕ) d : ℤ) ∣ n)
    have hind := (summable_subtype_iff_indicator (s := {c : ℕ+ | (Nat.gcd (c : ℕ) d : ℤ) ∣ n})
      (f := fun c : ℕ+ ↦ f (c : ℕ))).mp hsub
    exact hind.congr fun c ↦ by
      by_cases h : (Nat.gcd (c : ℕ) d : ℤ) ∣ n <;> simp [g, Set.indicator, h]
  let e : (Finset.Icc 1 d) × ℕ ≃ ℕ+ :=
    { toFun := fun x ↦ ⟨x.1.1 + x.2 * d, Nat.add_pos_left (Finset.mem_Icc.mp x.1.2).1 _⟩
      invFun := fun c ↦
        ⟨⟨((c : ℕ) - 1) % d + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _,
          Nat.succ_le_of_lt (Nat.mod_lt _ hd)⟩⟩, ((c : ℕ) - 1) / d⟩
      left_inv := fun ⟨⟨c', hc'⟩, j⟩ ↦ by
        obtain ⟨hc1, hcd⟩ := Finset.mem_Icc.mp hc'
        have hsub : c' + j * d - 1 = (c' - 1) + j * d := by omega
        have hmod : (c' - 1 + j * d) % d = c' - 1 := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hdiv : (c' - 1 + j * d) / d = j := by
          rw [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), zero_add]
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (c' + j * d - 1) % d + 1 = c'
          rw [hsub, hmod]; omega
        · change (c' + j * d - 1) / d = j
          rw [hsub, hdiv]
      right_inv := fun c ↦ by
        apply Subtype.ext
        change ((c : ℕ) - 1) % d + 1 + ((c : ℕ) - 1) / d * d = (c : ℕ)
        have hc1 : 1 ≤ (c : ℕ) := c.pos
        have hdm := Nat.mod_add_div ((c : ℕ) - 1) d
        rw [mul_comm (((c : ℕ) - 1) / d) d]
        omega }
  have hge : Summable (fun p : (Finset.Icc 1 d) × ℕ ↦ g (e p)) := e.summable_iff.mpr hg
  change (∑' c : ℕ+, g c) = _
  rw [← e.tsum_eq, hge.tsum_prod' (fun c' ↦ hge.comp_injective (Prod.mk_right_injective c')),
    tsum_fintype]
  have hstep : ∀ x : Finset.Icc 1 d,
      (∑' j : ℕ, g (e (x, j))) =
        if (Nat.gcd x.1 d : ℤ) ∣ n then ∑' j : ℕ, f (x.1 + j * d) else 0 := fun x ↦ by
    have he : ∀ j : ℕ, ((e (x, j) : ℕ+) : ℕ) = x.1 + j * d := fun _ ↦ rfl
    split_ifs with hgcd
    · refine tsum_congr fun j ↦ ?_
      dsimp only [g]
      rw [he, Nat.gcd_add_mul_right_left, ite_eq_left hgcd]
    · simp only [g, he, Nat.gcd_add_mul_right_left, ite_eq_right hgcd, tsum_zero]
  simp_rw [hstep]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun c' hc' ↦ ⟨⟨c', (Finset.mem_filter.mp hc').1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc').2⟩, rfl⟩)
    (fun _ _ ↦ rfl)
  exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩

/-- Splitting an absolutely convergent sum over `d : ℕ+` into the finite sum over divisors of `n`
(`n ≠ 0`) plus the infinite sum over `d : ℕ+` not dividing `n`. -/
theorem tsum_pnat_eq_sum_divisors_add_not_dvd {n : ℤ} (hn : n ≠ 0) {F : ℕ+ → ℂ}
    (hF : Summable F) :
    (∑' d : ℕ+, F d) =
      (∑ d ∈ n.natAbs.divisors.attach, F ⟨d.1, Nat.pos_of_mem_divisors d.2⟩) +
        ∑' d : ℕ+, if ¬ ((d : ℕ) : ℤ) ∣ n then F d else 0 := by
  let fS : n.natAbs.divisors → ℕ+ := fun x ↦ ⟨x.1, Nat.pos_of_mem_divisors x.2⟩
  let S : Finset ℕ+ := n.natAbs.divisors.attach.map
    ⟨fS, fun _ _ h ↦ Subtype.ext (congrArg (fun u : ℕ+ ↦ (u : ℕ)) h)⟩
  have hmemS : ∀ d : ℕ+, d ∈ S ↔ ((d : ℕ) : ℤ) ∣ n := fun d ↦ by
    simp only [S, fS, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨m, hm, heq⟩
      have hmd : m = (d : ℕ) := congrArg (fun u : ℕ+ ↦ (u : ℕ)) heq
      rw [← hmd]
      exact Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_divisors hm)
    · intro hdvd
      refine ⟨(d : ℕ), Nat.mem_divisors.mpr ⟨Int.ofNat_dvd_left.mp hdvd,
        Int.natAbs_ne_zero.mpr hn⟩, Subtype.ext rfl⟩
  have hsplit := hF.sum_add_tsum_compl (s := S)
  rw [← hsplit]
  congr 1
  · simp only [S, Finset.sum_map]; rfl
  · rw [← tsum_subtype_eq_of_support_subset (s := ((S : Set ℕ+)ᶜ)) (fun d hd ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hd
      simp [Set.mem_compl_iff, hmemS, hd.1])]
    refine tsum_congr fun d ↦ ?_
    have hnd : ¬ ((d.1 : ℕ) : ℤ) ∣ n := by
      intro hdvd
      exact d.2 (by simpa [Finset.mem_coe, hmemS] using hdvd)
    simp [hnd]

/-! ### 3. Uniform Shifted-Lattice Tail Bound -/

private lemma real_zpow_le_zpow_of_nonpos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {k : ℤ}
    (hk : k ≤ 0) :
    b ^ k ≤ a ^ k := by
  rw [← Real.rpow_intCast, ← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_nonpos ha hab (by exact_mod_cast hk)

private def boolPNatEquivNonzeroInt : (Bool × ℕ+) ≃ ({m : ℤ | m ≠ 0} : Set ℤ) where
  toFun x := match x.1 with
    | true => ⟨(x.2 : ℕ), Nat.cast_ne_zero.mpr x.2.ne_zero⟩
    | false => ⟨-((x.2 : ℕ) : ℤ), neg_ne_zero.mpr (Nat.cast_ne_zero.mpr x.2.ne_zero)⟩
  invFun m := (decide (0 < m.1), ⟨m.1.natAbs, Int.natAbs_pos.mpr m.2⟩)
  left_inv x := by
    rcases x with ⟨b, k⟩
    cases b
    · refine Prod.ext ?_ (Subtype.ext ?_)
      · change decide (0 < -((k : ℕ) : ℤ)) = false
        exact decide_eq_false_iff_not.mpr (by omega)
      · change (-((k : ℕ) : ℤ)).natAbs = (k : ℕ)
        rw [Int.natAbs_neg, Int.natAbs_natCast]
    · refine Prod.ext ?_ (Subtype.ext ?_)
      · change decide (0 < ((k : ℕ) : ℤ)) = true
        exact decide_eq_true (Nat.cast_pos.mpr k.pos)
      · exact Int.natAbs_natCast (k : ℕ)
  right_inv m := by
    rcases m with ⟨m, hm⟩
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · apply Subtype.ext
      have hdec : decide (0 < m) = false := decide_eq_false_iff_not.mpr (not_lt.mpr hlt.le)
      dsimp only
      rw [hdec]
      change -((m.natAbs : ℕ) : ℤ) = m
      have := Int.ofNat_natAbs_of_nonpos hlt.le
      omega
    · apply Subtype.ext
      have hdec : decide (0 < m) = true := decide_eq_true hgt
      dsimp only
      rw [hdec]
      change ((m.natAbs : ℕ) : ℤ) = m
      exact Int.natAbs_of_nonneg hgt.le

/-- For `d ≠ 0`, `¬ (d : ℤ) ∣ n`, `(Nat.gcd c d : ℤ) ∣ n`, and integer `Q ≤ -2`, the scaled
bilateral lattice sum `((d / gcd(c, d)) : ℂ) ^ Q * ∑' m : ℤ, (m + u_{c, d}) ^ Q` is bounded in
norm uniformly in `c` and `d` by `1 + 2 ^ (1 - Q) * (∑' k : ℕ+, (k : ℝ) ^ Q)`. -/
theorem norm_div_gcd_zpow_mul_tsum_le {n : ℤ} {c d : ℕ} (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) (hndvd : ¬ (d : ℤ) ∣ n) {Q : ℤ} (hQ : Q ≤ -2) :
    ‖(((d / Nat.gcd c d : ℕ) : ℂ) ^ Q *
        ∑' m : ℤ, (((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ Q)‖ ≤
      1 + (2 : ℝ) ^ (1 - Q) * (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ Q) := by
  set L : ℕ := d / Nat.gcd c d
  have hL_pos : 0 < L := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.gcd_dvd_right c d))
    (Nat.gcd_pos_of_pos_right c (Nat.pos_of_ne_zero hd))
  have hL_ge : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL_pos
  have hsum : Summable (fun m : ℤ ↦ (((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ Q) := by
    have h := HurwitzZeta.summable_int_add_zpow_neg (s := -Q) (by omega) ((shiftU n c d : ℝ) : ℂ)
    simpa [neg_neg, Complex.ofReal_add, Complex.ofReal_intCast] using h
  have hsum_norm : Summable (fun m : ℤ ↦ ‖(((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ Q‖) := hsum.norm
  have hsplit := hsum_norm.sum_add_tsum_compl (s := ({0} : Finset ℤ))
  have h0_bound : (L : ℝ) ^ Q * ‖(((0 : ℤ) : ℝ) + shiftU n c d : ℝ) ^ Q‖ ≤ 1 := by
    have hb_ne : minBStar n c d ≠ 0 := minBStar_ne_zero_of_not_dvd hd hgcd hndvd
    have hb_ge : (1 : ℝ) ≤ |(minBStar n c d : ℝ)| := by
      exact_mod_cast Int.one_le_abs hb_ne
    rw [Int.cast_zero, zero_add, shiftU_eq_div_div_gcd n c hd, Real.norm_eq_abs, abs_zpow, abs_div,
      abs_of_pos (Nat.cast_pos.mpr hL_pos : (0 : ℝ) < (L : ℝ)), div_zpow,
      mul_div_cancel₀ _ (zpow_ne_zero Q (Nat.cast_pos.mpr hL_pos).ne')]
    have hle : |(minBStar n c d : ℝ)| ^ Q ≤ (1 : ℝ) ^ Q :=
      real_zpow_le_zpow_of_nonpos (by positivity) hb_ge (by omega)
    simpa using hle
  have hnonzero_sum : Summable (fun m : ℤ ↦ if m = 0 then (0 : ℝ) else
      ‖(((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ Q‖) :=
    hsum_norm.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity) (fun m ↦ by
      split_ifs; · exact norm_nonneg _
      · exact le_rfl)
  have hnat : Summable (fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ Q) := by
    have h := summable_pnat_rpow_of_lt_neg_one (α := (Q : ℝ))
      (by exact_mod_cast (by omega : Q < -1))
    exact h.congr fun k ↦ by rw [Real.rpow_intCast]
  have hmaj_sum : Summable (fun m : ℤ ↦ if m = 0 then (0 : ℝ) else
      (2 : ℝ) ^ (-Q) * |(m : ℝ)| ^ Q) := by
    have hint : Summable (fun m : ℤ ↦ if m = 0 then (0 : ℝ) else |(m : ℝ)| ^ Q) := by
      have hprod : Summable (fun x : Bool × ℕ+ ↦ ((x.2 : ℕ) : ℝ) ^ Q) :=
        (summable_prod_of_nonneg (fun _ ↦ zpow_nonneg (Nat.cast_nonneg _) _)).mpr
          ⟨fun _ ↦ hnat, Summable.of_finite⟩
      have hsub : Summable (fun m : ({m : ℤ | m ≠ 0} : Set ℤ) ↦ |(m.1 : ℝ)| ^ Q) := by
        rw [← boolPNatEquivNonzeroInt.summable_iff]
        exact hprod.congr fun ⟨b, k⟩ ↦ by cases b <;> simp [boolPNatEquivNonzeroInt]
      have hind := (summable_subtype_iff_indicator (s := ({m : ℤ | m ≠ 0} : Set ℤ))
        (f := fun m : ℤ ↦ |(m : ℝ)| ^ Q)).mp hsub
      exact hind.congr fun m ↦ by by_cases hm : m = 0 <;> simp [Set.indicator, hm]
    exact (hint.mul_left ((2 : ℝ) ^ (-Q))).congr fun m ↦ by split_ifs <;> ring
  have hterm_le : ∀ m : ℤ, (if m = 0 then (0 : ℝ) else ‖(((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ Q‖) ≤
      (if m = 0 then (0 : ℝ) else (2 : ℝ) ^ (-Q) * |(m : ℝ)| ^ Q) := fun m ↦ by
    split_ifs with hm
    · exact le_rfl
    · obtain ⟨hgt, hle⟩ := shiftU_mem_Ioc hd hgcd
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have habs_u : |shiftU n c d| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hle⟩
      have hlow : |(m : ℝ)| / 2 ≤ |(m : ℝ) + shiftU n c d| := by
        have htri := abs_sub_abs_le_abs_sub (m : ℝ) (-shiftU n c d)
        rw [sub_neg_eq_add, abs_neg] at htri
        linarith
      rw [Complex.norm_zpow, Complex.norm_real, Real.norm_eq_abs]
      have hle_zpow : |(m : ℝ) + shiftU n c d| ^ Q ≤ (|(m : ℝ)| / 2) ^ Q :=
        real_zpow_le_zpow_of_nonpos (by positivity) hlow (by omega)
      rw [div_zpow, div_eq_mul_inv, ← zpow_neg, mul_comm] at hle_zpow
      exact hle_zpow
  have htail_eq : (∑' m : ℤ, if m = 0 then (0 : ℝ) else (2 : ℝ) ^ (-Q) * |(m : ℝ)| ^ Q) =
      (2 : ℝ) ^ (1 - Q) * (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ Q) := by
    rw [← tsum_subtype_eq_of_support_subset (s := ({m : ℤ | m ≠ 0} : Set ℤ)) (fun m hm ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall] at hm
      exact hm.1)]
    rw [← boolPNatEquivNonzeroInt.tsum_eq]
    have hprod : Summable (fun x : Bool × ℕ+ ↦ (2 : ℝ) ^ (-Q) * ((x.2 : ℕ) : ℝ) ^ Q) :=
      (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr
        ⟨fun _ ↦ hnat.mul_left _, Summable.of_finite⟩
    have hcongr : (fun x : Bool × ℕ+ ↦ if (boolPNatEquivNonzeroInt x).1 = 0 then (0 : ℝ) else
        (2 : ℝ) ^ (-Q) * |((boolPNatEquivNonzeroInt x).1 : ℝ)| ^ Q) =
      fun x ↦ (2 : ℝ) ^ (-Q) * ((x.2 : ℕ) : ℝ) ^ Q := by
      ext ⟨b, k⟩; cases b <;> simp [boolPNatEquivNonzeroInt, k.ne_zero]
    rw [hcongr, hprod.tsum_prod' (fun _ ↦ hnat.mul_left _), tsum_bool]
    simp_rw [tsum_mul_left]
    rw [show (2 : ℝ) ^ (-Q) * (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ Q) +
        (2 : ℝ) ^ (-Q) * (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ Q) =
      (2 : ℝ) * (2 : ℝ) ^ (-Q) * (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ Q) by ring,
      ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (1 : ℤ) + -Q = 1 - Q by ring]
  have hcompl_eq : (∑' m : ↑(({0} : Finset ℤ) : Set ℤ)ᶜ,
        ‖(((m.1 : ℝ) + shiftU n c d : ℝ) : ℂ) ^ Q‖) =
      ∑' m : ℤ, if m = 0 then (0 : ℝ) else ‖(((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ Q‖ := by
    rw [← tsum_subtype_eq_of_support_subset (s := (({0} : Finset ℤ) : Set ℤ)ᶜ) (fun m hm ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall] at hm
      simpa using hm.1)]
    refine tsum_congr fun m ↦ ?_
    have hm0 : m.1 ≠ 0 := by simpa using m.2
    simp [hm0]
  have hLQ_le : (L : ℝ) ^ Q ≤ 1 := by
    simpa using real_zpow_le_zpow_of_nonpos (by norm_num) hL_ge (by omega : Q ≤ 0)
  calc
    ‖((L : ℂ) ^ Q * ∑' m : ℤ, (((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ Q)‖
      = (L : ℝ) ^ Q * ‖∑' m : ℤ, (((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ Q‖ := by
        rw [norm_mul, Complex.norm_zpow, Complex.norm_natCast]
    _ ≤ (L : ℝ) ^ Q * ∑' m : ℤ, ‖(((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ Q‖ := by
        gcongr; exact norm_tsum_le_tsum_norm hsum_norm
    _ = (L : ℝ) ^ Q * ‖((((0 : ℤ) : ℝ) + shiftU n c d : ℝ) : ℂ) ^ Q‖ +
          (L : ℝ) ^ Q * ∑' m : ℤ, if m = 0 then (0 : ℝ) else
            ‖(((m : ℝ) + shiftU n c d : ℝ) : ℂ) ^ Q‖ := by
        rw [← hsplit, Finset.sum_singleton, hcompl_eq, mul_add]
    _ ≤ 1 + 1 * ((2 : ℝ) ^ (1 - Q) * ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ Q) := by
        refine add_le_add ?_ ?_
        · simpa [Complex.norm_zpow, Complex.norm_real] using h0_bound
        · refine mul_le_mul hLQ_le ?_ (tsum_nonneg fun m ↦ by split_ifs <;> positivity) zero_le_one
          rw [← htail_eq]
          exact hnonzero_sum.tsum_le_tsum hterm_le hmaj_sum
    _ = 1 + (2 : ℝ) ^ (1 - Q) * (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ Q) := by ring

end Papers.arxiv_2307_03144
