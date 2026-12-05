module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minchan Kang, "Integral periodic orbits on
   affine spaces", arXiv:2310.07404 (v1), https://arxiv.org/abs/2310.07404v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_07404.JacobianCongruence
public import Papers.arxiv_2310_07404.MatrixLemma

/-!
# Local-to-Global Period Formula and Effective Uniform Orbit Bound

Formalization of Theorem 1.1 (, Section 2) and Theorem 2.2 (effective uniform
orbit bound, Section 2) from Minchan Kang, *Integral periodic orbits on affine spaces*
(`arXiv:2310.07404v1`).

## Main declarations

* `Papers.arxiv_2310_07404.localPeriod_pos`, `Papers.arxiv_2310_07404.localPeriod_le`:
  positivity and upper bound $1 \le m \le p^N$ for the primitive period $m$ of the modulo-$p$
  reduction of an integral periodic point in $\mathbb{A}^N(\mathbb{Z})$.
* `Papers.arxiv_2310_07404.local_global_fixed_mod_p_decomposition`: decomposition $n = d p^e$
  with $1 \le d$ and $d \mid g(\tilde{D})$ when the reduced point is fixed modulo $p$.
* `Papers.arxiv_2310_07404.local_global_period_decomposition`,
  `Papers.arxiv_2310_07404.local_global_orbit_ncard_decomposition`: Theorem 1.1, factoring the
  primitive period $n$ (and orbit size $|\mathcal{O}_f(P)|$) of any integral periodic point
  $P \in \mathbb{A}^N(\mathbb{Z})$ ($N \ge 1$) as $n = m d p^e$
  with $1 \le d \le p^N - 1$ dividing $g(\tilde{D})$ and $e \ge 0$.
* `Papers.arxiv_2310_07404.effectiveOrbitBound`,
  `Papers.arxiv_2310_07404.effectiveOrbitBound_pos`,
  `Papers.arxiv_2310_07404.primitivePeriod_le_effectiveOrbitBound`,
  `Papers.arxiv_2310_07404.orbit_ncard_le_effectiveOrbitBound`: Theorem 2.2, giving the explicit
  uniform bound $C(N) = 2^N (2^N - 1) \cdot 3^N (3^N - 1) > 0$ depending only on $N \ge 1$.

## Source correspondence

`main.tex` (`arXiv:2310.07404v1`):
* Section 1 (`Introduction`, , lines 185–189) and Section 2 (`Reduction Modulo
  Prime`, lines 222–275): `local_global_fixed_mod_p_decomposition`,
  `local_global_period_decomposition`, `local_global_orbit_ncard_decomposition`.
* Section 2 (Theorem 2.2, lines 277–285): `effectiveOrbitBound`,
  `primitivePeriod_le_effectiveOrbitBound`, `orbit_ncard_le_effectiveOrbitBound`.

## Formalization Notes

None.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AffineSpace
open PaperLib.AlgebraicGeometry.AffineSpace
open scoped Matrix

namespace Papers.arxiv_2310_07404

open scoped Papers.arxiv_2310_07404

/-! ### 1. Local Period Bounds over $\mathbb{F}_p$ -/

section LocalPeriod

/-- For a prime `p` and a periodic integral point `P` on `𝔸(Fin N; Spec (.of ℤ))`, the local
primitive period of `reduceModPPoint p N P` is strictly positive. -/
lemma localPeriod_pos {N p : ℕ}
    {f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))}
    {P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))}
    (hP : IsPeriodicPoint (endoPointStep f) P) :
    0 < primitivePeriod (endoPointOverStep (reduceModPEndo p N f)) (reduceModPPoint p N P) :=
  primitivePeriod_pos (isPeriodicPoint_reduceModP hP)

/-- For a prime `p`, the primitive period of any `𝔽_p`-point under an `𝔽_p`-endomorphism of
`𝔸(Fin N; Spec (.of (ZMod p)))` is at most `p ^ N`. -/
lemma primitivePeriod_zmod_le {N p : ℕ} [Fact p.Prime]
    (g : { g : 𝔸(Fin N; Spec (.of (ZMod p))) ⟶ 𝔸(Fin N; Spec (.of (ZMod p))) //
      g.IsOver (Spec (.of (ZMod p))) })
    (Q : { Q : Spec (.of (ZMod p)) ⟶ 𝔸(Fin N; Spec (.of (ZMod p))) //
      Q.IsOver (Spec (.of (ZMod p))) }) :
    primitivePeriod (endoPointOverStep g) Q ≤ p ^ N := by
  by_cases hQ : IsPeriodicPoint (endoPointOverStep g) Q
  swap
  · rw [(primitivePeriod_eq_zero_iff _ _).mpr hQ]; exact Nat.zero_le _
  have himg_eq :
      ((affPointEquiv N (ZMod p)) '' orbit (endoPointOverStep g) Q).ncard =
        (orbit (endoPointOverStep g) Q).ncard :=
    Set.ncard_image_of_injective _ (affPointEquiv N (ZMod p)).injective
  calc primitivePeriod (endoPointOverStep g) Q
      = (orbit (endoPointOverStep g) Q).ncard := (ncard_orbit_eq_primitivePeriod hQ).symm
    _ = ((affPointEquiv N (ZMod p)) '' orbit (endoPointOverStep g) Q).ncard := himg_eq.symm
    _ ≤ (Set.univ : Set (Fin N → ZMod p)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Nat.card (Fin N → ZMod p) := Set.ncard_univ _
    _ = Fintype.card (Fin N → ZMod p) := Nat.card_eq_fintype_card
    _ = p ^ N := by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- For a prime `p` and an integral point `P`, the local primitive period of `reduceModPPoint p N P`
is at most `p ^ N`. -/
lemma localPeriod_le {N p : ℕ} [Fact p.Prime]
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    primitivePeriod (endoPointOverStep (reduceModPEndo p N f)) (reduceModPPoint p N P) ≤ p ^ N :=
  primitivePeriod_zmod_le (reduceModPEndo p N f) (reduceModPPoint p N P)

end LocalPeriod

/-! ### 2. Fixed-Point Modulo $p$ Inductive Reduction -/

section FixedModP

private lemma one_sub_mul_geom_sum {α : Type*} [Ring α] (B : α) (n : ℕ) :
    (1 - B) * (∑ j ∈ Finset.range n, B ^ j) = 1 - B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one]
    simp_rw [pow_succ']
    have hcomm : (1 - B) * B = B * (1 - B) := by noncomm_ring
    rw [← Finset.mul_sum (Finset.range n) (fun k ↦ B ^ k) B, ← mul_assoc, hcomm, mul_assoc, ih]
    noncomm_ring

private lemma pow_matrixOrderG_mulVec_eq_of_pow_mulVec_eq {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) (ZMod p)} {v : Fin N → ZMod p} {M : ℕ} (hM : 1 ≤ M)
    (hAM : (A ^ M) *ᵥ v = v) :
    (A ^ matrixOrderG hN A) *ᵥ v = v := by
  set g := matrixOrderG hN A
  have hidemp : IsIdempotentElem (A ^ g) := isIdempotentElem_pow_matrixOrderG hN A
  have hmul_pow : ∀ m : ℕ, (A ^ (m * M)) *ᵥ v = v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, pow_add, ← Matrix.mulVec_mulVec, hAM, ih]
  have hle : g ≤ g * M := Nat.le_mul_of_pos_right g hM
  have hAgw : (A ^ g) *ᵥ (v - (A ^ g) *ᵥ v) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hidemp.eq, sub_self]
  have hAmdw : (A ^ (g * M)) *ᵥ (v - (A ^ g) *ᵥ v) = 0 := by
    calc (A ^ (g * M)) *ᵥ (v - (A ^ g) *ᵥ v)
        = (A ^ ((g * M - g) + g)) *ᵥ (v - (A ^ g) *ᵥ v) := by congr 2; omega
      _ = (A ^ (g * M - g) * A ^ g) *ᵥ (v - (A ^ g) *ᵥ v) := by rw [pow_add]
      _ = (A ^ (g * M - g)) *ᵥ ((A ^ g) *ᵥ (v - (A ^ g) *ᵥ v)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hAgw, Matrix.mulVec_zero]
  have hcomm : A ^ (g * M) * A ^ g = A ^ g * A ^ (g * M) := by
    rw [← pow_add, ← pow_add, add_comm]
  calc (A ^ g) *ᵥ v
      = (A ^ g) *ᵥ ((A ^ (g * M)) *ᵥ v) := by rw [hmul_pow g]
    _ = (A ^ g * A ^ (g * M)) *ᵥ v := Matrix.mulVec_mulVec _ _ _
    _ = (A ^ (g * M) * A ^ g) *ᵥ v := by rw [hcomm]
    _ = (A ^ (g * M)) *ᵥ ((A ^ g) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (A ^ (g * M)) *ᵥ (v - (A ^ g) *ᵥ v) + (A ^ (g * M)) *ᵥ ((A ^ g) *ᵥ v) := by
        rw [hAmdw, zero_add]
    _ = (A ^ (g * M)) *ᵥ ((v - (A ^ g) *ᵥ v) + (A ^ g) *ᵥ v) :=
        (Matrix.mulVec_add _ _ _).symm
    _ = (A ^ (g * M)) *ᵥ v := by rw [sub_add_cancel]
    _ = v := hmul_pow g

private lemma dvd_div_gcd_and_gcd_mul_eq {g k d : ℕ} (hg : 0 < g)
    (hd : d ∣ g / Nat.gcd g k) :
    d * Nat.gcd g k ∣ g ∧ Nat.gcd g (k * d) = Nat.gcd g k * d := by
  set c := Nat.gcd g k
  have hc_pos : 0 < c := Nat.gcd_pos_of_pos_left k hg
  obtain ⟨g', hg'⟩ : ∃ g', g = c * g' := Nat.gcd_dvd_left g k
  obtain ⟨k', hk'⟩ : ∃ k', k = c * k' := Nat.gcd_dvd_right g k
  have hgc_div : g / c = g' := by rw [hg', Nat.mul_div_cancel_left _ hc_pos]
  rw [hgc_div] at hd
  have hcop : Nat.Coprime g' k' := by
    have hgcd_c : Nat.gcd (c * g') (c * k') = c := by rw [← hg', ← hk']
    rw [Nat.gcd_mul_left, Nat.mul_eq_left hc_pos.ne'] at hgcd_c
    exact hgcd_c
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq⟩ := hd
    exact ⟨q, by rw [hg', hq]; ring⟩
  · obtain ⟨q, hq⟩ := hd
    have hcop_q : Nat.Coprime q k' := hcop.coprime_dvd_left ⟨d, by rw [hq, mul_comm]⟩
    calc Nat.gcd g (k * d)
        = Nat.gcd (c * g') (c * (k' * d)) := by rw [hg', hk', mul_assoc]
      _ = c * Nat.gcd g' (k' * d) := Nat.gcd_mul_left c g' (k' * d)
      _ = c * d := by
          rw [hq, mul_comm k' d, Nat.gcd_mul_left d q k', hcop_q.gcd_eq_one, mul_one]

private lemma endoPointStep_iterateEndo (N : ℕ)
    (g : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) (k : ℕ) :
    endoPointStep (S := Spec (.of ℤ)) (iterateEndo g k) =
      (endoPointStep (S := Spec (.of ℤ)) g)^[k] := by
  funext Q
  rw [endoPointStep_def, iterate_endoPointStep]

private lemma fixed_mod_p_induction {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    (D₀ : Matrix (Fin N) (Fin N) (ZMod p)) (n₀ : ℕ) :
    ∀ (k : ℕ) (g : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))),
      1 ≤ k →
      IsPeriodicPoint (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))) →
      primitivePeriod (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))) = n₀ →
      (∀ i, (p : ℤ) ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) i) →
      (intEndoJacobianAtZero g).map (Int.castRingHom (ZMod p)) = D₀ ^ k →
      ∃ d e : ℕ, 1 ≤ d ∧ d * Nat.gcd (matrixOrderG hN D₀) k ∣ matrixOrderG hN D₀ ∧
        n₀ = d * p ^ e := by
  induction n₀ using Nat.strong_induction_on with
  | ind n₀ ih =>
    intro k g hk hgP hn₀ hmod hJac
    have hn₀_pos : 0 < n₀ := hn₀ ▸ primitivePeriod_pos hgP
    by_cases hn₀_one : n₀ = 1
    · exact ⟨1, 0, le_refl 1, by simpa using Nat.gcd_dvd_left (matrixOrderG hN D₀) k,
        by simp [hn₀_one]⟩
    have hn₀_gt : 1 < n₀ := by omega
    let P₀ : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)) := zeroSection (Fin N) (Spec (.of ℤ))
    let a₁ : Fin N → ℤ := intPointEquiv N (P₀ ≫ g)
    have ha₁_ne : a₁ ≠ 0 := by
      intro ha0
      have hfix : (endoPointStep g)^[1] P₀ = P₀ := by
        apply (intPointEquiv N).injective
        rw [Function.iterate_one, endoPointStep_def, intPointEquiv_zeroSection]
        exact ha0
      have hdvd1 : n₀ ∣ 1 := hn₀ ▸ primitivePeriod_dvd_of_iterate_eq hfix
      have hle1 := Nat.le_of_dvd Nat.one_pos hdvd1
      omega
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, a₁ i₀ ≠ 0 := Function.ne_iff.mp ha₁_ne
    have hex_s : ∃ s : ℕ, ¬ ∀ i, (p : ℤ) ^ (s + 1) ∣ a₁ i := by
      refine ⟨(a₁ i₀).natAbs, fun hall ↦ ?_⟩
      have hdvd_nat : p ^ ((a₁ i₀).natAbs + 1) ∣ (a₁ i₀).natAbs :=
        Int.natCast_dvd.mp (hall i₀)
      have habs_pos : 0 < (a₁ i₀).natAbs := Int.natAbs_pos.mpr hi₀
      have hle := Nat.le_of_dvd habs_pos hdvd_nat
      have hlt2 : (a₁ i₀).natAbs < 2 ^ ((a₁ i₀).natAbs + 1) :=
        lt_trans Nat.lt_two_pow_self
          (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
      have hlt : (a₁ i₀).natAbs < p ^ ((a₁ i₀).natAbs + 1) :=
        lt_of_lt_of_le hlt2 (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
      omega
    classical
    let r : ℕ := Nat.find hex_s
    have hr_not : ¬ ∀ i, (p : ℤ) ^ (r + 1) ∣ a₁ i := Nat.find_spec hex_s
    have hr_dvd : ∀ i, (p : ℤ) ^ r ∣ a₁ i := by
      cases hr0 : r with
      | zero => intro i; simp
      | succ r' =>
        have hlt : r' < r := hr0 ▸ Nat.lt_succ_self r'
        have hnot := Nat.find_min hex_s hlt
        push Not at hnot
        exact hnot
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      apply hr_not
      intro i
      rw [hr_eq, zero_add, pow_one]
      exact hmod i
    have hr_dvd' := hr_dvd
    choose α hα using hr_dvd'
    let vtilde : Fin N → ZMod p := fun i ↦ (α i : ZMod p)
    have hvtilde_ne : vtilde ≠ 0 := by
      intro hv0
      apply hr_not
      intro i
      have h0 : (α i : ZMod p) = 0 := congrFun hv0 i
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      obtain ⟨c, hc⟩ := h0
      exact ⟨c, by rw [hα i, hc, pow_succ]; ring⟩
    have hgeom := intEndo_iterate_zero_geomSum_mod g hr_dvd n₀
    have hper_n₀ : intPointEquiv N (P₀ ≫ iterateEndo g n₀) = 0 := by
      have h1 : (endoPointStep g)^[n₀] P₀ = P₀ := hn₀ ▸ iterate_primitivePeriod (endoPointStep g) P₀
      rw [iterate_endoPointStep] at h1
      rw [h1, intPointEquiv_zeroSection]
    have hdvd_sum_p : ∀ i,
        (p : ℤ) ∣ ((∑ j ∈ Finset.range n₀, intEndoJacobianAtZero g ^ j) *ᵥ α) i := by
      intro i
      have hi := hgeom i
      rw [hper_n₀, Pi.zero_apply] at hi
      have h2r : (p : ℤ) ^ (r + 1) ∣ (p : ℤ) ^ (2 * r) := pow_dvd_pow _ (by omega)
      have hpr1 : (p : ℤ) ^ (r + 1) ∣
          ((∑ j ∈ Finset.range n₀, intEndoJacobianAtZero g ^ j) *ᵥ a₁) i :=
        h2r.trans (Int.modEq_zero_iff_dvd.mp hi.symm)
      have hmul_eq : ((∑ j ∈ Finset.range n₀, intEndoJacobianAtZero g ^ j) *ᵥ a₁) i =
          (p : ℤ) ^ r * ((∑ j ∈ Finset.range n₀, intEndoJacobianAtZero g ^ j) *ᵥ α) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (∑ l ∈ Finset.range n₀, intEndoJacobianAtZero g ^ l) i j * a₁ j = _
        rw [hα j]; ring
      rw [hmul_eq, pow_succ] at hpr1
      have hpr_ne : (p : ℤ) ^ r ≠ 0 :=
        pow_ne_zero r (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      exact (mul_dvd_mul_iff_left hpr_ne).mp hpr1
    let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
    let B : Matrix (Fin N) (Fin N) (ZMod p) := D₀ ^ k
    have hB_eq : (intEndoJacobianAtZero g).map φ = B := hJac
    have hsum_v : (∑ j ∈ Finset.range n₀, B ^ j) *ᵥ vtilde = 0 := by
      have hmap_pow : ∀ (m : ℕ) (i j : Fin N),
          φ ((intEndoJacobianAtZero g ^ m) i j) = (B ^ m) i j := by
        intro m
        induction m with
        | zero =>
          intro i j
          simp [Matrix.one_apply]
        | succ m ihm =>
          intro i j
          rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, map_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_mul, ihm i l, ← Matrix.map_apply (M := intEndoJacobianAtZero g) (f := φ),
            hB_eq]
      funext i
      have h0 : φ (((∑ j ∈ Finset.range n₀, intEndoJacobianAtZero g ^ j) *ᵥ α) i) = 0 := by
        rw [eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hdvd_sum_p i
      rw [Pi.zero_apply, ← h0]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.sum_apply, vtilde,
        eq_intCast]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ (hmap_pow j i x).symm
    have hBn₀ : (B ^ n₀) *ᵥ vtilde = vtilde := by
      have h1 : ((1 - B) * (∑ j ∈ Finset.range n₀, B ^ j)) *ᵥ vtilde = 0 := by
        rw [← Matrix.mulVec_mulVec, hsum_v, Matrix.mulVec_zero]
      rw [one_sub_mul_geom_sum, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
      exact h1.symm
    have hex_d : ∃ d : ℕ, 1 ≤ d ∧ (B ^ d) *ᵥ vtilde = vtilde := ⟨n₀, hn₀_pos, hBn₀⟩
    let d₁ : ℕ := Nat.find hex_d
    have hd₁_pos : 1 ≤ d₁ := (Nat.find_spec hex_d).1
    have hd₁_fix : (B ^ d₁) *ᵥ vtilde = vtilde := (Nat.find_spec hex_d).2
    have hd₁_min : ∀ m : ℕ, 1 ≤ m → m < d₁ → (B ^ m) *ᵥ vtilde ≠ vtilde := fun m hm1 hmlt ↦
      fun hm_eq ↦ Nat.find_min hex_d hmlt ⟨hm1, hm_eq⟩
    have hd₁_dvd_n₀ : d₁ ∣ n₀ := by
      have hmul_d₁ : ∀ q : ℕ, (B ^ (q * d₁)) *ᵥ vtilde = vtilde := by
        intro q
        induction q with
        | zero => simp
        | succ q ihq => rw [Nat.succ_mul, pow_add, ← Matrix.mulVec_mulVec, hd₁_fix, ihq]
      have hmod_fix : (B ^ (n₀ % d₁)) *ᵥ vtilde = vtilde := by
        calc (B ^ (n₀ % d₁)) *ᵥ vtilde
            = (B ^ (n₀ % d₁)) *ᵥ ((B ^ ((n₀ / d₁) * d₁)) *ᵥ vtilde) := by
                rw [hmul_d₁ (n₀ / d₁)]
          _ = (B ^ (n₀ % d₁ + (n₀ / d₁) * d₁)) *ᵥ vtilde := by
                rw [Matrix.mulVec_mulVec, ← pow_add]
          _ = (B ^ n₀) *ᵥ vtilde := by
                rw [add_comm, mul_comm (n₀ / d₁) d₁, Nat.div_add_mod]
          _ = vtilde := hBn₀
      refine Nat.dvd_of_mod_eq_zero ?_
      by_contra hmod0
      exact hd₁_min (n₀ % d₁) (Nat.pos_of_ne_zero hmod0) (Nat.mod_lt n₀ hd₁_pos) hmod_fix
    by_cases hd₁_one : d₁ = 1
    · have hB_fix : B *ᵥ vtilde = vtilde := by simpa [hd₁_one] using hd₁_fix
      have hBj_fix : ∀ j : ℕ, (B ^ j) *ᵥ vtilde = vtilde := by
        intro j
        induction j with
        | zero => simp
        | succ j ihj => rw [pow_succ, ← Matrix.mulVec_mulVec, hB_fix, ihj]
      have hnsmul : (n₀ : ZMod p) • vtilde = 0 := by
        have hsum_eq : (∑ j ∈ Finset.range n₀, B ^ j) *ᵥ vtilde = (n₀ : ZMod p) • vtilde := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          have hterm : ∀ j ∈ Finset.range n₀,
              ∑ l : Fin N, (B ^ j) i l * vtilde l = vtilde i := fun j _ ↦ congrFun (hBj_fix j) i
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Pi.smul_apply, smul_eq_mul]
        rw [← hsum_eq, hsum_v]
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, vtilde j₀ ≠ 0 := Function.ne_iff.mp hvtilde_ne
      have hp_dvd_n₀ : p ∣ n₀ := by
        have h0 : (n₀ : ZMod p) * vtilde j₀ = 0 := by
          simpa [Pi.smul_apply, smul_eq_mul] using congrFun hnsmul j₀
        have hn0_zmod : (n₀ : ZMod p) = 0 := (mul_eq_zero.mp h0).resolve_right hj₀
        exact (ZMod.natCast_eq_zero_iff n₀ p).mp hn0_zmod
      let g' := iterateEndo g p
      have hp_two : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hsub_lt : n₀ / p < n₀ := Nat.div_lt_self hn₀_pos (by omega)
      have hg'P : IsPeriodicPoint (endoPointStep g') P₀ := by
        rw [endoPointStep_iterateEndo]; exact isPeriodicPoint_iterate hgP p
      have hn'_eq : primitivePeriod (endoPointStep g') P₀ = n₀ / p := by
        rw [endoPointStep_iterateEndo, primitivePeriod_iterate_of_dvd hgP (hn₀.symm ▸ hp_dvd_n₀),
          hn₀]
      have hmod1 : ∀ i, (p : ℤ) ^ 1 ∣ intPointEquiv N (P₀ ≫ g) i := fun i ↦ by
        rw [pow_one]; exact hmod i
      have hmod' : ∀ i, (p : ℤ) ∣ intPointEquiv N (P₀ ≫ g') i := fun i ↦ by
        have h := dvd_intPointEquiv_zeroSection_iterateEndo g hmod1 p i
        rwa [pow_one] at h
      have hJac' : (intEndoJacobianAtZero g').map φ = D₀ ^ (k * p) := by
        rw [intEndoJacobianAtZero_iterateEndo_map_zmod g hmod p, hJac, ← pow_mul]
      obtain ⟨d, e', hd1, hd_gcd, hn_div⟩ :=
        ih (n₀ / p) hsub_lt (k * p) g' (Nat.mul_pos hk (by omega)) hg'P hn'_eq hmod' hJac'
      refine ⟨d, e' + 1, hd1, ?_, ?_⟩
      · have hgcd_dvd : Nat.gcd (matrixOrderG hN D₀) k ∣ Nat.gcd (matrixOrderG hN D₀) (k * p) :=
          Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_right k p)
        exact (Nat.mul_dvd_mul_left d hgcd_dvd).trans hd_gcd
      · calc n₀ = (n₀ / p) * p := (Nat.div_mul_cancel hp_dvd_n₀).symm
          _ = (d * p ^ e') * p := by rw [hn_div]
          _ = d * p ^ (e' + 1) := by rw [pow_succ]; ring
    · have hd₁_gt : 1 < d₁ := by omega
      set g_ord := matrixOrderG hN D₀
      have hg_ord_pos : 0 < g_ord := matrixOrderG_pos hN D₀
      have hD₀_kd₁ : (D₀ ^ (k * d₁)) *ᵥ vtilde = vtilde := by
        rw [pow_mul]; exact hd₁_fix
      have hD₀_gord : (D₀ ^ g_ord) *ᵥ vtilde = vtilde :=
        pow_matrixOrderG_mulVec_eq_of_pow_mulVec_eq hN (Nat.mul_pos hk hd₁_pos) hD₀_kd₁
      let q := g_ord / Nat.gcd g_ord k
      have hq_pos : 1 ≤ q :=
        Nat.div_pos (Nat.gcd_le_left k hg_ord_pos) (Nat.gcd_pos_of_pos_left k hg_ord_pos)
      have hg_dvd_kq : g_ord ∣ k * q := by
        obtain ⟨a, ha⟩ := Nat.gcd_dvd_left g_ord k
        obtain ⟨b, hb⟩ := Nat.gcd_dvd_right g_ord k
        have hc_pos : 0 < Nat.gcd g_ord k := Nat.gcd_pos_of_pos_left k hg_ord_pos
        have hq_eq : q = a := by
          dsimp [q]
          conv_lhs => lhs; rw [ha]
          exact Nat.mul_div_cancel_left a hc_pos
        refine ⟨b, ?_⟩
        rw [hq_eq, hb]
        conv_rhs => rw [ha]
        ring
      have hBq : (B ^ q) *ᵥ vtilde = vtilde := by
        obtain ⟨m, hm⟩ := hg_dvd_kq
        have hmul_g : ∀ t : ℕ, (D₀ ^ (t * g_ord)) *ᵥ vtilde = vtilde := by
          intro t
          induction t with
          | zero => simp
          | succ t iht => rw [Nat.succ_mul, pow_add, ← Matrix.mulVec_mulVec, hD₀_gord, iht]
        change ((D₀ ^ k) ^ q) *ᵥ vtilde = vtilde
        rw [← pow_mul, hm, mul_comm]
        exact hmul_g m
      have hd₁_dvd_q : d₁ ∣ q := by
        have hmul_d₁ : ∀ t : ℕ, (B ^ (t * d₁)) *ᵥ vtilde = vtilde := by
          intro t
          induction t with
          | zero => simp
          | succ t iht => rw [Nat.succ_mul, pow_add, ← Matrix.mulVec_mulVec, hd₁_fix, iht]
        have hmod_fix : (B ^ (q % d₁)) *ᵥ vtilde = vtilde := by
          calc (B ^ (q % d₁)) *ᵥ vtilde
              = (B ^ (q % d₁)) *ᵥ ((B ^ ((q / d₁) * d₁)) *ᵥ vtilde) := by
                  rw [hmul_d₁ (q / d₁)]
            _ = (B ^ (q % d₁ + (q / d₁) * d₁)) *ᵥ vtilde := by
                  rw [Matrix.mulVec_mulVec, ← pow_add]
            _ = (B ^ q) *ᵥ vtilde := by
                  rw [add_comm, mul_comm (q / d₁) d₁, Nat.div_add_mod]
            _ = vtilde := hBq
        refine Nat.dvd_of_mod_eq_zero ?_
        by_contra hmod0
        exact hd₁_min (q % d₁) (Nat.pos_of_ne_zero hmod0) (Nat.mod_lt q hd₁_pos) hmod_fix
      obtain ⟨hd₁_gcd_dvd, hgcd_kd₁⟩ := dvd_div_gcd_and_gcd_mul_eq hg_ord_pos hd₁_dvd_q
      let g' := iterateEndo g d₁
      have hsub_lt : n₀ / d₁ < n₀ := Nat.div_lt_self hn₀_pos hd₁_gt
      have hg'P : IsPeriodicPoint (endoPointStep g') P₀ := by
        rw [endoPointStep_iterateEndo]; exact isPeriodicPoint_iterate hgP d₁
      have hn'_eq : primitivePeriod (endoPointStep g') P₀ = n₀ / d₁ := by
        rw [endoPointStep_iterateEndo, primitivePeriod_iterate_of_dvd hgP (hn₀.symm ▸ hd₁_dvd_n₀),
          hn₀]
      have hmod1 : ∀ i, (p : ℤ) ^ 1 ∣ intPointEquiv N (P₀ ≫ g) i := fun i ↦ by
        rw [pow_one]; exact hmod i
      have hmod' : ∀ i, (p : ℤ) ∣ intPointEquiv N (P₀ ≫ g') i := fun i ↦ by
        have h := dvd_intPointEquiv_zeroSection_iterateEndo g hmod1 d₁ i
        rwa [pow_one] at h
      have hJac' : (intEndoJacobianAtZero g').map φ = D₀ ^ (k * d₁) := by
        rw [intEndoJacobianAtZero_iterateEndo_map_zmod g hmod d₁, hJac, ← pow_mul]
      obtain ⟨d', e, hd'1, hd'_gcd, hn_div⟩ :=
        ih (n₀ / d₁) hsub_lt (k * d₁) g' (Nat.mul_pos hk hd₁_pos) hg'P hn'_eq hmod' hJac'
      refine ⟨d' * d₁, e, Nat.mul_pos hd'1 hd₁_pos, ?_, ?_⟩
      · have hassoc : (d' * d₁) * Nat.gcd g_ord k = d' * Nat.gcd g_ord (k * d₁) := by
          rw [hgcd_kd₁]; ring
        rw [hassoc]
        exact hd'_gcd
      · calc n₀ = (n₀ / d₁) * d₁ := (Nat.div_mul_cancel hd₁_dvd_n₀).symm
          _ = (d' * p ^ e) * d₁ := by rw [hn_div]
          _ = (d' * d₁) * p ^ e := by ring

/-- When `zeroSection (Fin N) (Spec (.of ℤ))` is periodic under `g` and fixed modulo `p`, its
primitive period factors as `d * p ^ e` with `1 ≤ d` and `d ∣ matrixOrderG hN D̃`. -/
theorem local_global_fixed_mod_p_decomposition {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    (g : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hgP : IsPeriodicPoint (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))))
    (hmod : ∀ i, (p : ℤ) ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) i) :
    ∃ d e : ℕ, 1 ≤ d ∧
      d ∣ matrixOrderG hN ((intEndoJacobianAtZero g).map (Int.castRingHom (ZMod p))) ∧
      primitivePeriod (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))) = d * p ^ e := by
  set D₀ := (intEndoJacobianAtZero g).map (Int.castRingHom (ZMod p))
  obtain ⟨d, e, hd1, hd_gcd, hn⟩ :=
    fixed_mod_p_induction hN D₀
      (primitivePeriod (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))))
      1 g (le_refl 1) hgP rfl hmod (pow_one D₀).symm
  rw [Nat.gcd_one_right, mul_one] at hd_gcd
  exact ⟨d, e, hd1, hd_gcd, hn⟩

end FixedModP

/-! ### 3. Main Local-to-Global Theorem (Theorem 1.1) and Effective Uniform Bound (Theorem 2.2) -/

section MainTheorems

/-- **Local-to-global period formula** (Theorem 1.1,  of `arXiv:2310.07404v1`):
for `N ≥ 1`, any prime `p`, and any periodic integral point `P ∈ 𝔸^N(ℤ)` of `f`, its primitive
period `n` factors as `n = m * d * p ^ e` where `m` is the local primitive period of `P mod p` in
`𝔸^N(𝔽_p)`, `1 ≤ d ≤ p ^ N - 1` (moreover `d` divides `matrixOrderG` of the reduced Jacobian at the
origin after passing to `f ^ m` and translating `P` to `0`), and `e ≥ 0`. -/
theorem local_global_period_decomposition {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hP : IsPeriodicPoint (endoPointStep f) P) :
    let m := primitivePeriod (endoPointOverStep (reduceModPEndo p N f)) (reduceModPPoint p N P)
    let g := conjByIntPoint P (iterateEndo f m)
    ∃ d e : ℕ, 1 ≤ d ∧ d ≤ p ^ N - 1 ∧
      d ∣ matrixOrderG hN ((intEndoJacobianAtZero g).map (Int.castRingHom (ZMod p))) ∧
      primitivePeriod (endoPointStep f) P = m * d * p ^ e := by
  intro m g
  have hm_dvd : m ∣ primitivePeriod (endoPointStep f) P := primitivePeriod_reduceModP_dvd hP
  let fm := iterateEndo f m
  have hfm_P : IsPeriodicPoint (endoPointStep fm) P := by
    rw [endoPointStep_iterateEndo]; exact isPeriodicPoint_iterate hP m
  have hfm_per :
      primitivePeriod (endoPointStep fm) P = primitivePeriod (endoPointStep f) P / m := by
    rw [endoPointStep_iterateEndo, primitivePeriod_iterate_of_dvd hP hm_dvd]
  have hg_zero : IsPeriodicPoint (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))) :=
    (isPeriodicPoint_zeroSection_conjByIntPoint_iff P fm).mpr hfm_P
  have hg_per :
      primitivePeriod (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))) =
        primitivePeriod (endoPointStep f) P / m := by
    rw [primitivePeriod_zeroSection_conjByIntPoint P fm, hfm_per]
  have hmod : ∀ i, (p : ℤ) ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) i := by
    intro i
    rw [intPointEquiv_zeroSection_conjByIntPoint, Pi.sub_apply,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    have h1 : (fun j ↦ (intPointEquiv N (P ≫ fm) j : ZMod p)) =
        (fun j ↦ (intPointEquiv N P j : ZMod p)) := by
      have hred_m :
          (endoPointOverStep (reduceModPEndo p N f))^[m] (reduceModPPoint p N P) =
            reduceModPPoint p N P :=
        iterate_primitivePeriod _ _
      have hcoe := congrArg Subtype.val hred_m
      have h1_endo := congrArg Subtype.val (reduceModPEndo_iterateEndo (p := p) f m)
      have h1_pt := congrArg Subtype.val (reduceModPPoint_comp (p := p) P (iterateEndo f m))
      dsimp only at h1_endo h1_pt
      rw [iterate_endoPointOverStep_coe, ← h1_endo, ← h1_pt] at hcoe
      have hpt := congrArg (affPointEquiv N (ZMod p)) (Subtype.ext hcoe)
      simpa only [affPointEquiv_reduceModPPoint] using hpt
    exact congrFun h1 i
  obtain ⟨d, e, hd1, hd_dvd_gord, hn_div⟩ :=
    local_global_fixed_mod_p_decomposition hN g hg_zero hmod
  have hd_le : d ≤ p ^ N - 1 :=
    (Nat.le_of_dvd (matrixOrderG_pos hN _) hd_dvd_gord).trans (matrixOrderG_le hN _)
  refine ⟨d, e, hd1, hd_le, hd_dvd_gord, ?_⟩
  calc primitivePeriod (endoPointStep f) P
      = m * (primitivePeriod (endoPointStep f) P / m) := (Nat.mul_div_cancel' hm_dvd).symm
    _ = m * (d * p ^ e) := by rw [← hg_per, hn_div]
    _ = m * d * p ^ e := by ring

/-- Orbit-cardinality form of Theorem 1.1: for `N ≥ 1` and any prime `p`,
the orbit size `|(orbit (endoPointStep f) P)|` of a periodic point `P ∈ 𝔸^N(ℤ)` equals `m * d * p^e`
where `m` is the orbit size of `P mod p` in `𝔸^N(𝔽_p)` and `1 ≤ d ≤ p ^ N - 1`. -/
theorem local_global_orbit_ncard_decomposition {N p : ℕ} [Fact p.Prime] (hN : 0 < N)
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hP : IsPeriodicPoint (endoPointStep f) P) :
    let m :=
      (orbit (endoPointOverStep (reduceModPEndo p N f)) (reduceModPPoint p N P)).ncard
    ∃ d e : ℕ, 1 ≤ d ∧ d ≤ p ^ N - 1 ∧
      (orbit (endoPointStep f) P).ncard = m * d * p ^ e := by
  intro m
  have hm_eq : m =
      primitivePeriod (endoPointOverStep (reduceModPEndo p N f)) (reduceModPPoint p N P) :=
    ncard_orbit_eq_primitivePeriod (isPeriodicPoint_reduceModP hP)
  obtain ⟨d, e, hd1, hdle, _, hn⟩ := local_global_period_decomposition (p := p) hN f P hP
  refine ⟨d, e, hd1, hdle, ?_⟩
  rw [ncard_orbit_eq_primitivePeriod hP, hm_eq]
  exact hn

/-- Explicit uniform upper bound `C(N) = 2^N (2^N - 1) · 3^N (3^N - 1)` from Theorem 2.2 of
`arXiv:2310.07404v1`. -/
def effectiveOrbitBound (N : ℕ) : ℕ :=
  (2 ^ N * (2 ^ N - 1)) * (3 ^ N * (3 ^ N - 1))

/-- Definitional characterization of `effectiveOrbitBound`. -/
lemma effectiveOrbitBound_def (N : ℕ) :
    effectiveOrbitBound N = (2 ^ N * (2 ^ N - 1)) * (3 ^ N * (3 ^ N - 1)) := rfl

/-- `effectiveOrbitBound N` is strictly positive for every `N ≥ 1`. -/
theorem effectiveOrbitBound_pos {N : ℕ} (hN : 0 < N) : 0 < effectiveOrbitBound N := by
  have h2 : 1 ≤ 2 ^ N - 1 := by
    have : 2 ≤ 2 ^ N := Nat.pow_le_pow_right (n := 2) (by decide) hN
    omega
  have h3 : 1 ≤ 3 ^ N - 1 := by
    have : 3 ≤ 3 ^ N := Nat.pow_le_pow_right (n := 3) (by decide) hN
    omega
  exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos N) h2)
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) h3)

/-- **Effective uniform bound on primitive periods** (Theorem 2.2 of `arXiv:2310.07404v1`): for
every `N ≥ 1`, any integral point `P ∈ 𝔸^N(ℤ)` has primitive period at most
`effectiveOrbitBound N`. -/
theorem primitivePeriod_le_effectiveOrbitBound {N : ℕ} (hN : 0 < N)
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    primitivePeriod (endoPointStep f) P ≤ effectiveOrbitBound N := by
  by_cases hP : IsPeriodicPoint (endoPointStep f) P
  swap
  · rw [(primitivePeriod_eq_zero_iff _ _).mpr hP]; exact Nat.zero_le _
  set n := primitivePeriod (endoPointStep f) P
  have hn_pos : 0 < n := primitivePeriod_pos hP
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set m₂ := primitivePeriod (endoPointOverStep (reduceModPEndo 2 N f)) (reduceModPPoint 2 N P)
  set m₃ := primitivePeriod (endoPointOverStep (reduceModPEndo 3 N f)) (reduceModPPoint 3 N P)
  have hm₂_le : m₂ ≤ 2 ^ N := localPeriod_le f P
  have hm₃_le : m₃ ≤ 3 ^ N := localPeriod_le f P
  obtain ⟨d₂, e₂, _, hd₂_le, _, hn₂⟩ := local_global_period_decomposition (p := 2) hN f P hP
  obtain ⟨d₃, e₃, hd₃_pos, hd₃_le, _, hn₃⟩ := local_global_period_decomposition (p := 3) hN f P hP
  have hm₃_pos : 0 < m₃ := localPeriod_pos hP
  have h2e_dvd : 2 ^ e₂ ∣ m₃ * d₃ := by
    have hdvd : 2 ^ e₂ ∣ (m₃ * d₃) * 3 ^ e₃ := ⟨m₂ * d₂, by rw [← hn₃, hn₂]; ring⟩
    have hcop : Nat.Coprime (2 ^ e₂) (3 ^ e₃) := (by decide : Nat.Coprime 2 3).pow e₂ e₃
    exact hcop.dvd_of_dvd_mul_right hdvd
  have h2e_le : 2 ^ e₂ ≤ 3 ^ N * (3 ^ N - 1) :=
    (Nat.le_of_dvd (Nat.mul_pos hm₃_pos hd₃_pos) h2e_dvd).trans (Nat.mul_le_mul hm₃_le hd₃_le)
  calc n = (m₂ * d₂) * 2 ^ e₂ := hn₂
    _ ≤ (2 ^ N * (2 ^ N - 1)) * (3 ^ N * (3 ^ N - 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hm₂_le hd₂_le) h2e_le
    _ = effectiveOrbitBound N := rfl

/-- **Effective uniform bound on orbit sizes** (Theorem 2.2 of `arXiv:2310.07404v1`): for every
`N ≥ 1`, any periodic integral point `P ∈ 𝔸^N(ℤ)` has orbit size at most `effectiveOrbitBound N`. -/
theorem orbit_ncard_le_effectiveOrbitBound {N : ℕ} (hN : 0 < N)
    (f : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (P : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hP : IsPeriodicPoint (endoPointStep f) P) :
    (orbit (endoPointStep f) P).ncard ≤ effectiveOrbitBound N := by
  rw [ncard_orbit_eq_primitivePeriod hP]
  exact primitivePeriod_le_effectiveOrbitBound hN f P

end MainTheorems

end Papers.arxiv_2310_07404
