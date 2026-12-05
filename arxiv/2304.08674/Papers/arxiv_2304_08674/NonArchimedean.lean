module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08674.Defs

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Totient
import TauCeti.Data.ZMod.Count

/-!
# Non-Archimedean Exponential Sums and Local Bounds (§2.1, Part I)

This module formalizes the finite-level non-archimedean identities and bounds in Subsection 2.1
("Non-archimedean work") of Victor Y. Wang, *Prime Hasse principles via Diophantine second moments*
(`arXiv:2304.08674v1`, `main.tex`, lines 500--760), under standard
Lean axioms (the dyadic summation and singular series convergence results follow in
`Papers.arxiv_2304_08674.NonArchimedeanSeries`).

## Main declarations

- `Papers.arxiv_2304_08674.sum_divisors_sixCubesLocalSum_eq_charSum`,
  `Papers.arxiv_2304_08674.sum_divisors_sixCubesLocalSum_eq_card`: eq. `(2.7)`.
- `Papers.arxiv_2304_08674.localExpSum_mul_of_coprime`,
  `Papers.arxiv_2304_08674.normedLocalExpSum_mul_of_coprime`,
  `Papers.arxiv_2304_08674.sixCubesLocalSum_mul_of_coprime`: Proposition 2.2.
- `Papers.arxiv_2304_08674.sixCubesLocalSum_one_eq_sum_cubicExpSum`: cubic exponential-sum
  formula for $S^+_{\mathbf{0}}(n; 1)$.
- `Papers.arxiv_2304_08674.abs_sixCubesLocalSum_le_one`: Lemma 2.3.
- `Papers.arxiv_2304_08674.sum_Ico_sixCubesLocalSum_le_divisor_sum`: divisor reduction for
  Lemma 2.4.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`):
  `\label{EQN:key-density-relation-to-S^+_0(n;d)}`, `\label{LEM:sum-S^+_0(n)-trivially}`.

## Formalization Notes

None.
-/

public section

open Complex Diophantine Finset PaperLib

namespace Papers.arxiv_2304_08674

/-! ### 1. Exponential Sum Primitives and Eq. `(2.7)` -/

private def coprimeUnits (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (Nat.Coprime · n)
private def lcmFilter (m d : ℕ) : Finset ℕ := (Finset.Icc 1 m).filter (fun n ↦ Nat.lcm n d = m)
private def modThreeBox (n d : ℕ) : Finset (Fin 3 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range n).filter
    (fun y ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (y i : ℤ)))
private def modSixBox (n d : ℕ) : Finset (Fin 6 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 6 ↦ Finset.range n).filter
    (fun x ↦ (d : ℤ) ∣ sumThreeCubes (firstThree fun i ↦ (x i : ℤ)) ∧
      (d : ℤ) ∣ sumThreeCubes (lastThree fun i ↦ (x i : ℤ)))

private lemma modAddExp_mul_left_mul_right {m d : ℤ} (hd : d ≠ 0) (x : ℤ) :
    GaussSum.modAddExp (d * m) (d * x) = GaussSum.modAddExp m x := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [GaussSum.modAddExp_zero_left]
  · rw [GaussSum.modAddExp_def, GaussSum.modAddExp_def]; congr 1
    rw [show (2 : ℂ) * ↑Real.pi * I * ↑(d * x) / ↑(d * m) =
        (d : ℂ) * (2 * ↑Real.pi * I * ↑x) / ((d : ℂ) * (m : ℂ)) by push_cast; ring,
      mul_div_mul_left _ _ (Int.cast_ne_zero.mpr hd)]

private lemma modAddExp_nat_pow (m x : ℤ) (a : ℕ) :
    GaussSum.modAddExp m ((a : ℤ) * x) = GaussSum.modAddExp m x ^ a := by
  induction a with
  | zero => simp [GaussSum.modAddExp_zero_right]
  | succ a ih => push_cast; rw [add_mul, one_mul, GaussSum.modAddExp_add, ih, pow_succ]

private lemma modAddExp_eq_one_iff {q : ℕ} (hq : 1 ≤ q) (K : ℤ) :
    GaussSum.modAddExp (q : ℤ) K = 1 ↔ (q : ℤ) ∣ K := by
  refine ⟨fun h1 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (GaussSum.modAddExp_def (q : ℤ) K ▸ h1)
    have hqC : ((q : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hkeq : (K : ℂ) = ((q : ℤ) : ℂ) * (k : ℂ) :=
      mul_left_cancel₀ h2pi (by have hdiv := (div_eq_iff hqC).mp hk; linear_combination hdiv)
    exact ⟨k, by exact_mod_cast hkeq⟩
  · subst hc
    exact (GaussSum.modAddExp_congr (by positivity) (Int.modEq_iff_dvd.mpr ⟨-c, by ring⟩)).trans
      (GaussSum.modAddExp_zero_right _)

private lemma sum_range_modAddExp_mul {q : ℕ} (hq : 1 ≤ q) (K : ℤ) :
    ∑ a ∈ Finset.range q, GaussSum.modAddExp (q : ℤ) ((a : ℤ) * K) =
      if (q : ℤ) ∣ K then (q : ℂ) else 0 := by
  simp_rw [modAddExp_nat_pow]; split_ifs with hdvd
  · rw [(modAddExp_eq_one_iff hq K).mpr hdvd]; simp
  · rw [geom_sum_eq (mt (modAddExp_eq_one_iff hq K).mp hdvd), ← modAddExp_nat_pow,
      (modAddExp_eq_one_iff hq _).mpr (dvd_mul_right _ _)]; simp

private lemma sum_Icc_modAddExp_mul {q : ℕ} (hq : 1 ≤ q) (K : ℤ) :
    ∑ a ∈ Finset.Icc 1 q, GaussSum.modAddExp (q : ℤ) ((a : ℤ) * K) =
      if (q : ℤ) ∣ K then (q : ℂ) else 0 := by
  rw [← sum_range_modAddExp_mul hq K,
    show Finset.range q = insert 0 (Finset.Ico 1 q) by ext a; simp; omega,
    show Finset.Icc 1 q = insert q (Finset.Ico 1 q) by ext a; simp; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp [(modAddExp_eq_one_iff hq _).mpr (dvd_mul_right _ _), GaussSum.modAddExp_zero_right]

private lemma sum_pi_comp_castHom {M : Type*} [AddCommMonoid M] :
    ∀ (s : ℕ) {n q : ℕ} [NeZero n] [NeZero q] (hnq : n ∣ q) (f : (Fin s → ZMod n) → M),
      ∑ x : Fin s → ZMod q, f (fun i ↦ ZMod.castHom hnq (ZMod n) (x i)) =
        ((q / n) ^ s) • ∑ r : Fin s → ZMod n, f r
  | 0, _, _, _, _, _, f => by
    rw [Fintype.sum_unique, Fintype.sum_unique, pow_zero, one_smul]
    exact congrArg f (Subsingleton.elim _ _)
  | s + 1, n, q, _, _, hnq, f => by
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (s + 1) ↦ ZMod q), Fintype.sum_prod_type]
    have hstep : ∀ x₀ : ZMod q,
        ∑ xs : Fin s → ZMod q,
          f (fun i ↦ ZMod.castHom hnq (ZMod n) (@Fin.cons s (fun _ ↦ ZMod q) x₀ xs i)) =
        ((q / n) ^ s) • ∑ rs : Fin s → ZMod n,
          f (@Fin.cons s (fun _ ↦ ZMod n) (x₀.val : ZMod n) rs) := fun x₀ ↦ by
      have hcons : ∀ xs : Fin s → ZMod q,
          (fun i ↦ ZMod.castHom hnq (ZMod n) (@Fin.cons s (fun _ ↦ ZMod q) x₀ xs i)) =
            @Fin.cons s (fun _ ↦ ZMod n) (x₀.val : ZMod n)
              (fun j ↦ ZMod.castHom hnq (ZMod n) (xs j)) := fun xs ↦ by
        ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
        rw [Fin.cons_zero, Fin.cons_zero, ZMod.castHom_apply, ZMod.natCast_val]
      simp_rw [hcons]
      exact sum_pi_comp_castHom s hnq
        (fun rs ↦ f (@Fin.cons s (fun _ ↦ ZMod n) (x₀.val : ZMod n) rs))
    trans ∑ x₀ : ZMod q, ((q / n) ^ s) • ∑ rs : Fin s → ZMod n,
        f (@Fin.cons s (fun _ ↦ ZMod n) (x₀.val : ZMod n) rs)
    · exact Finset.sum_congr rfl fun x₀ _ ↦ hstep x₀
    rw [← Finset.smul_sum,
      ZMod.sum_comp_natCast_val hnq
        (fun z : ZMod n ↦ ∑ rs : Fin s → ZMod n, f (@Fin.cons s (fun _ ↦ ZMod n) z rs)),
      smul_smul, ← pow_succ]
    congr 1
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (s + 1) ↦ ZMod n), Fintype.sum_prod_type]
    rfl

private lemma sum_coprimeUnits_eq_sum_units {M : Type*} [AddCommMonoid M] (q : ℕ) [NeZero q]
    (f : ℤ → M) (hf : ∀ u v : ℤ, u ≡ v [ZMOD (q : ℤ)] → f u = f v) :
    ∑ u ∈ coprimeUnits q, f (u : ℤ) = ∑ v : (ZMod q)ˣ, f ((v : ZMod q).val : ℤ) := by
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) with rfl | hq2
  · rw [show coprimeUnits 1 = {1} by decide, Finset.sum_singleton, Fintype.sum_unique]
    exact hf _ _ (Int.modEq_iff_dvd.mpr ⟨((default : (ZMod 1)ˣ) : ZMod 1).val - 1, by ring⟩)
  · let _ : Fact (1 < q) := ⟨hq2⟩
    refine Finset.sum_bij (fun u hu ↦ ZMod.unitOfCoprime u (Finset.mem_filter.mp hu).2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [coprimeUnits, mem_filter, mem_Icc] at ha₁ ha₂
      have hlt₁ : a₁ < q := lt_of_le_of_ne ha₁.1.2 fun h ↦ by
        subst h; rw [Nat.coprime_self] at ha₁; omega
      have hlt₂ : a₂ < q := lt_of_le_of_ne ha₂.1.2 fun h ↦ by
        subst h; rw [Nat.coprime_self] at ha₂; omega
      have hcoe : (a₁ : ZMod q) = (a₂ : ZMod q) := by
        simpa using congrArg (fun v : (ZMod q)ˣ ↦ (v : ZMod q)) heq
      rw [← ZMod.val_natCast_of_lt hlt₁, ← ZMod.val_natCast_of_lt hlt₂, hcoe]
    · intro v _
      have hv_pos : 1 ≤ (v : ZMod q).val := by
        by_contra h0; have hv0 : (v : ZMod q).val = 0 := by omega
        exact v.ne_zero (by rw [← ZMod.natCast_zmod_val (v : ZMod q), hv0, Nat.cast_zero])
      exact ⟨(v : ZMod q).val, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hv_pos, (ZMod.val_lt _).le⟩, ZMod.val_coe_unit_coprime v⟩,
        Units.ext (ZMod.natCast_zmod_val _)⟩
    · intro a ha
      simp only [coprimeUnits, mem_filter, mem_Icc] at ha
      have hlt : a < q := lt_of_le_of_ne ha.1.2 fun h ↦ by
        subst h; rw [Nat.coprime_self] at ha; omega
      simp [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt]

private lemma sum_Icc_eq_sum_divisors_coprimeUnits {M : Type*} [AddCommMonoid M] {q : ℕ}
    (hq : 1 ≤ q) (f : ℕ → M) :
    ∑ a ∈ Finset.Icc 1 q, f a = ∑ m ∈ q.divisors, ∑ u ∈ coprimeUnits m, f ((q / m) * u) := by
  rw [Finset.sum_sigma']
  refine (Finset.sum_bij (fun (p : (m : ℕ) × ℕ) _ ↦ (q / p.1) * p.2) ?_ ?_ ?_
    (fun _ _ ↦ rfl)).symm
  · rintro ⟨m, u⟩ hp
    simp only [mem_sigma, Nat.mem_divisors, coprimeUnits, mem_filter, mem_Icc] at hp
    have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h ↦ by subst h; simp at hp
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hq hp.1.1) hm_pos) hp.2.1.1,
      (Nat.mul_le_mul_left _ hp.2.1.2).trans (by rw [Nat.div_mul_cancel hp.1.1])⟩
  · rintro ⟨m₁, u₁⟩ hp₁ ⟨m₂, u₂⟩ hp₂ heq
    simp only [mem_sigma, Nat.mem_divisors, coprimeUnits, mem_filter, mem_Icc] at hp₁ hp₂
    dsimp only at heq
    have hg : ∀ m u : ℕ, m ∣ q → Nat.Coprime u m → Nat.gcd ((q / m) * u) q = q / m := by
      intro m u hmq hcop
      conv_lhs => enter [2]; rw [← Nat.div_mul_cancel hmq]
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    have hdiv_eq : q / m₁ = q / m₂ := by
      rw [← hg m₁ u₁ hp₁.1.1 hp₁.2.2, ← hg m₂ u₂ hp₂.1.1 hp₂.2.2, heq]
    have hm_eq : m₁ = m₂ := by
      rw [← Nat.div_div_self hp₁.1.1 hp₁.1.2, hdiv_eq, Nat.div_div_self hp₂.1.1 hp₂.1.2]
    subst hm_eq
    exact Sigma.ext rfl (heq_of_eq
      (Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hq hp₁.1.1) (by omega)) heq))
  · intro a ha
    simp only [mem_Icc] at ha
    set g := Nat.gcd a q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hq
    have hgq : g ∣ q := Nat.gcd_dvd_right a q
    have hga : g ∣ a := Nat.gcd_dvd_left a q
    refine ⟨⟨q / g, a / g⟩, ?_, ?_⟩
    · simp only [mem_sigma, Nat.mem_divisors, coprimeUnits, mem_filter, mem_Icc]
      exact ⟨⟨Nat.div_dvd_of_dvd hgq, by omega⟩,
        ⟨⟨Nat.div_pos (Nat.le_of_dvd ha.1 hga) hg_pos, Nat.div_le_div_right ha.2⟩,
          Nat.coprime_div_gcd_div_gcd hg_pos⟩⟩
    · dsimp only; rw [Nat.div_div_self hgq (by omega), Nat.mul_div_cancel' hga]

private lemma inflate_zmod_six_sum {q n d m : ℕ} [NeZero q] [NeZero n] (hnq : n ∣ q)
    (hdn : d ∣ n) (hmn : m ∣ n) (u : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 6 → ZMod q ↦
        ZMod.castHom (dvd_trans hdn hnq) (ZMod d) (sumThreeCubes (firstThree x)) = 0 ∧
          ZMod.castHom (dvd_trans hdn hnq) (ZMod d) (sumThreeCubes (lastThree x)) = 0),
      GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ ((x i).val : ℤ))) =
    (((q / n : ℕ) : ℂ) ^ 6) *
      ∑ r ∈ Finset.univ.filter (fun r : Fin 6 → ZMod n ↦
          ZMod.castHom hdn (ZMod d) (sumThreeCubes (firstThree r)) = 0 ∧
            ZMod.castHom hdn (ZMod d) (sumThreeCubes (lastThree r)) = 0),
        GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ ((r i).val : ℤ))) := by
  let g : (Fin 6 → ZMod n) → ℂ := fun r ↦
    if ZMod.castHom hdn (ZMod d) (sumThreeCubes (firstThree r)) = 0 ∧
        ZMod.castHom hdn (ZMod d) (sumThreeCubes (lastThree r)) = 0 then
      GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ ((r i).val : ℤ))) else 0
  have hpred : ∀ x : Fin 6 → ZMod q,
      (ZMod.castHom (dvd_trans hdn hnq) (ZMod d) (sumThreeCubes (firstThree x)) = 0 ∧
        ZMod.castHom (dvd_trans hdn hnq) (ZMod d) (sumThreeCubes (lastThree x)) = 0) ↔
      (ZMod.castHom hdn (ZMod d)
        (sumThreeCubes (firstThree fun i ↦ ZMod.castHom hnq (ZMod n) (x i))) = 0 ∧
        ZMod.castHom hdn (ZMod d)
          (sumThreeCubes (lastThree fun i ↦ ZMod.castHom hnq (ZMod n) (x i))) = 0) := fun x ↦ by
    have hc : ∀ w : Fin 3 → ZMod q,
        ZMod.castHom (dvd_trans hdn hnq) (ZMod d) (sumThreeCubes w) =
          ZMod.castHom hdn (ZMod d)
            (sumThreeCubes fun j ↦ ZMod.castHom hnq (ZMod n) (w j)) := fun w ↦ by
      rw [← ZMod.castHom_comp hdn hnq, RingHom.comp_apply, map_sumThreeCubes]
    rw [hc (firstThree x), hc (lastThree x)]; simp [firstThree_def, lastThree_def]
  have hlhs :
      (∑ x ∈ Finset.univ.filter (fun x : Fin 6 → ZMod q ↦
          ZMod.castHom (dvd_trans hdn hnq) (ZMod d) (sumThreeCubes (firstThree x)) = 0 ∧
            ZMod.castHom (dvd_trans hdn hnq) (ZMod d) (sumThreeCubes (lastThree x)) = 0),
        GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ ((x i).val : ℤ)))) =
      ∑ x : Fin 6 → ZMod q, g (fun i ↦ ZMod.castHom hnq (ZMod n) (x i)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext x; simp only [mem_filter, mem_univ, true_and]; exact hpred x)
      fun x hx ↦ ?_
    have hm0 : (m : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr fun h ↦ NeZero.ne n (by subst h; simpa using hmn)
    symm
    refine GaussSum.modAddExp_congr hm0 ((Int.ModEq.refl (u : ℤ)).mul ?_)
    have hc : ∀ i : Fin 6,
        (((ZMod.castHom hnq (ZMod n) (x i)).val : ℤ)) ≡ ((x i).val : ℤ) [ZMOD (m : ℤ)] := fun i ↦ by
      refine Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hmn) ?_
      rw [← ZMod.intCast_eq_intCast_iff, ZMod.castHom_apply, ZMod.natCast_val]
      simp
    simp only [sixCubesForm_def, sumThreeCubes_def, firstThree_apply, lastThree_apply]
    exact (((hc _).pow 3).add ((hc _).pow 3) |>.add ((hc _).pow 3)).sub
      (((hc _).pow 3).add ((hc _).pow 3) |>.add ((hc _).pow 3))
  rw [hlhs, sum_pi_comp_castHom 6 hnq g, nsmul_eq_mul, Nat.cast_pow, Finset.sum_filter]

/-- Character-sum divisor identity: for a positive modulus $q$ divisible by $d$, the normalized
additive character sum over $a \in \mathbb{Z}/q\mathbb{Z}$ and $x \in (\mathbb{Z}/q\mathbb{Z})^6$
with $d \mid F_0(y), F_0(z)$ equals $\sum_{n \mid q} n^{-6} S^+_{\mathbf{0}}(n; d)$. -/
theorem sum_divisors_sixCubesLocalSum_eq_charSum {q d : ℕ} [NeZero q] (hdq : d ∣ q) :
    ((q : ℂ) ^ 6)⁻¹ *
      (∑ a : ZMod q, ∑ x ∈ Finset.univ.filter
          (fun x : Fin 6 → ZMod q ↦
            ZMod.castHom hdq (ZMod d) (sumThreeCubes (firstThree x)) = 0 ∧
              ZMod.castHom hdq (ZMod d) (sumThreeCubes (lastThree x)) = 0),
        ZMod.stdAddChar (a * sixCubesForm x)) =
      ∑ n ∈ q.divisors, ((n : ℂ) ^ 6)⁻¹ * (sixCubesLocalSum n d : ℂ) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  set S_q := Finset.univ.filter fun x : Fin 6 → ZMod q ↦
    ZMod.castHom hdq (ZMod d) (sumThreeCubes (firstThree x)) = 0 ∧
      ZMod.castHom hdq (ZMod d) (sumThreeCubes (lastThree x)) = 0
  have ha_bij :
      (∑ a : ZMod q, ∑ x ∈ S_q, ZMod.stdAddChar (a * sixCubesForm x)) =
      ∑ a ∈ Finset.Icc 1 q, ∑ x ∈ S_q,
        GaussSum.modAddExp (q : ℤ) ((a : ℤ) * sixCubesForm (fun i ↦ ((x i).val : ℤ))) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Icc 1 q)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 : ∀ a : ℕ, GaussSum.modAddExp (q : ℤ)
        ((a : ℤ) * sixCubesForm (fun i ↦ ((x i).val : ℤ))) =
        ZMod.stdAddChar ((a : ZMod q) * sixCubesForm x) := fun a ↦ by
      rw [GaussSum.modAddExp_natCast_eq_stdAddChar q]; congr 1
      simp [sixCubesForm_def, sumThreeCubes_def, firstThree_apply, lastThree_apply]
    have h2 : ∑ a : ZMod q, ZMod.stdAddChar (a * sixCubesForm x) =
        ∑ a ∈ Finset.range q,
          GaussSum.modAddExp (q : ℤ) ((a : ℤ) * sixCubesForm (fun i ↦ ((x i).val : ℤ))) := by
      simp_rw [h1]
      conv_lhs => enter [2, a]; rw [← ZMod.natCast_zmod_val a]
      exact ZMod.sum_val_eq_sum_range (fun a ↦ ZMod.stdAddChar ((a : ZMod q) * sixCubesForm x))
    rw [h2, sum_range_modAddExp_mul hq, sum_Icc_modAddExp_mul hq]
  rw [ha_bij, sum_Icc_eq_sum_divisors_coprimeUnits hq,
    ← Finset.sum_fiberwise_of_maps_to (g := fun m ↦ Nat.lcm m d) (t := q.divisors)
      (fun m hm ↦ Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.mem_divisors.mp hm).1 hdq, by omega⟩),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_dvd := (Nat.mem_divisors.mp hn).1
  have hn1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hn_dvd hq
  let _ : NeZero n := ⟨by omega⟩
  by_cases hdn : d ∣ n
  · have hfilt : q.divisors.filter (fun m ↦ Nat.lcm m d = n) = lcmFilter n d := by
      ext m; simp only [mem_filter, Nat.mem_divisors, lcmFilter, mem_Icc]
      refine ⟨fun ⟨_, hlcm⟩ ↦ ⟨⟨Nat.one_le_iff_ne_zero.mpr fun h ↦ by
        subst h; simp at hlcm; omega,
        by rw [← hlcm]; exact Nat.le_of_dvd (hlcm ▸ hn1) (Nat.dvd_lcm_left m d)⟩, hlcm⟩,
        fun ⟨_, hlcm⟩ ↦ ⟨⟨by rw [← hlcm] at hn_dvd; exact dvd_trans (Nat.dvd_lcm_left m d) hn_dvd,
          by omega⟩, hlcm⟩⟩
    have hm_inner : ∀ m ∈ lcmFilter n d, ∀ u ∈ coprimeUnits m,
        ∑ x ∈ S_q,
          GaussSum.modAddExp (q : ℤ)
            ((((q / m) * u : ℕ) : ℤ) * sixCubesForm (fun i ↦ ((x i).val : ℤ))) =
        (((q / n : ℕ) : ℂ) ^ 6) *
          ∑ r ∈ Finset.univ.filter (fun r : Fin 6 → ZMod n ↦
              ZMod.castHom hdn (ZMod d) (sumThreeCubes (firstThree r)) = 0 ∧
                ZMod.castHom hdn (ZMod d) (sumThreeCubes (lastThree r)) = 0),
            GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ ((r i).val : ℤ))) := by
      intro m hm u _
      obtain ⟨⟨hm1, _⟩, hlcm⟩ := by simpa [lcmFilter] using hm
      have hmn : m ∣ n := hlcm ▸ Nat.dvd_lcm_left m d
      have hm_dvd : m ∣ q := dvd_trans hmn hn_dvd
      have hqm0 : ((q / m : ℕ) : ℤ) ≠ 0 := by
        have : 1 ≤ q / m := Nat.div_pos (Nat.le_of_dvd hq hm_dvd) hm1; positivity
      have hred : ∀ x ∈ S_q,
          GaussSum.modAddExp (q : ℤ)
            ((((q / m) * u : ℕ) : ℤ) * sixCubesForm (fun i ↦ ((x i).val : ℤ))) =
          GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ ((x i).val : ℤ))) := by
        intro x _
        rw [show (q : ℤ) = ((q / m : ℕ) : ℤ) * (m : ℤ) by
          exact_mod_cast (Nat.div_mul_cancel hm_dvd).symm, Nat.cast_mul, mul_assoc]
        exact modAddExp_mul_left_mul_right hqm0 _
      rw [Finset.sum_congr rfl hred]
      exact inflate_zmod_six_sum hn_dvd hdn hmn u
    have hsum_n :
        (∑ m ∈ lcmFilter n d, ∑ u ∈ coprimeUnits m, ∑ x ∈ S_q,
          GaussSum.modAddExp (q : ℤ)
            ((((q / m) * u : ℕ) : ℤ) * sixCubesForm (fun i ↦ ((x i).val : ℤ)))) =
        (((q / n : ℕ) : ℂ) ^ 6) * (sixCubesLocalSum n d : ℂ) := by
      rw [sixCubesLocalSum_eq_sum_zmod n d hdn]
      change _ = (((q / n : ℕ) : ℂ) ^ 6) * ∑ m ∈ lcmFilter n d, ∑ u ∈ coprimeUnits m, _
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (hm_inner m hm)
    rw [hfilt, hsum_n]
    have hqnC : ((n : ℂ) * ((q / n : ℕ) : ℂ)) = (q : ℂ) := by
      exact_mod_cast Nat.mul_div_cancel' hn_dvd
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqn_ne : ((q / n : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hq hn_dvd) hn1))
    rw [← hqnC]; field_simp
  · have hempty : q.divisors.filter (fun m ↦ Nat.lcm m d = n) = ∅ := by
      ext m; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro _ hlcm; exact hdn (hlcm ▸ Nat.dvd_lcm_right m d)
    rw [hempty, sixCubesLocalSum_eq_zero_of_not_dvd hdn]; simp

/-- Modular point-count divisor identity: for a positive modulus $q$ divisible by $d$, the
normalized modular solution count of $F(x) = 0$ with $d \mid F_0(y), F_0(z)$ in
$(\mathbb{Z}/q\mathbb{Z})^6$ equals $\sum_{n \mid q} n^{-6} S^+_{\mathbf{0}}(n; d)$. -/
theorem sum_divisors_sixCubesLocalSum_eq_card {q d : ℕ} [NeZero q] (hdq : d ∣ q) :
    ((q : ℝ) ^ 5)⁻¹ *
      ((Finset.univ.filter fun x : Fin 6 → ZMod q ↦
          sixCubesForm x = 0 ∧
            ZMod.castHom hdq (ZMod d) (sumThreeCubes (firstThree x)) = 0 ∧
            ZMod.castHom hdq (ZMod d) (sumThreeCubes (lastThree x)) = 0).card : ℝ) =
      ∑ n ∈ q.divisors, ((n : ℝ) ^ 6)⁻¹ * sixCubesLocalSum n d := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  apply Complex.ofReal_injective; push_cast
  rw [← sum_divisors_sixCubesLocalSum_eq_charSum hdq, Finset.sum_comm]
  have horth : ∀ z : ZMod q,
      (∑ a : ZMod q, ZMod.stdAddChar (a * z)) = if z = 0 then (q : ℂ) else 0 := fun z ↦ by
    conv_lhs => enter [2, a]; rw [← ZMod.natCast_zmod_val a]
    rw [ZMod.sum_val_eq_sum_range (fun a ↦ ZMod.stdAddChar ((a : ZMod q) * z))]
    have hbij : (∑ a ∈ Finset.range q, ZMod.stdAddChar ((a : ZMod q) * z)) =
        ∑ a ∈ Finset.range q, GaussSum.modAddExp (q : ℤ) ((a : ℤ) * (z.val : ℤ)) :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [GaussSum.modAddExp_natCast_eq_stdAddChar q]; simp
    rw [hbij, sum_range_modAddExp_mul hq]
    refine if_congr ?_ rfl rfl
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  simp_rw [horth, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_filter]
  have hfilt : (Finset.univ.filter fun x : Fin 6 → ZMod q ↦
      (ZMod.castHom hdq (ZMod d) (sumThreeCubes (firstThree x)) = 0 ∧
        ZMod.castHom hdq (ZMod d) (sumThreeCubes (lastThree x)) = 0) ∧ sixCubesForm x = 0) =
      Finset.univ.filter fun x : Fin 6 → ZMod q ↦
        sixCubesForm x = 0 ∧
          ZMod.castHom hdq (ZMod d) (sumThreeCubes (firstThree x)) = 0 ∧
          ZMod.castHom hdq (ZMod d) (sumThreeCubes (lastThree x)) = 0 := by
    ext x; simp only [mem_filter, mem_univ, true_and]; tauto
  rw [hfilt]
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-! ### 2. Multiplicativity Properties (Proposition 2.2) -/

private lemma cubicExpSum_crt_split (u₁ u₂ : ℤ) {n₁ n₂ : ℕ} (hcop : Nat.Coprime n₁ n₂) :
    GaussSum.cubicExpSum ((n₂ : ℤ) * u₁ + (n₁ : ℤ) * u₂) (n₁ * n₂) =
      GaussSum.cubicExpSum u₁ n₁ * GaussSum.cubicExpSum u₂ n₂ := by
  rcases eq_or_ne n₁ 0 with rfl | hn₁
  · simp
  rcases eq_or_ne n₂ 0 with rfl | hn₂
  · simp
  let _ : NeZero n₁ := ⟨hn₁⟩
  let _ : NeZero n₂ := ⟨hn₂⟩
  let _ : NeZero (n₁ * n₂) := ⟨mul_ne_zero hn₁ hn₂⟩
  simp only [GaussSum.cubicExpSum_def, ← ZMod.sum_val_eq_sum_range]
  rw [Fintype.sum_mul_sum]
  let e : ZMod (n₁ * n₂) ≃+* ZMod n₁ × ZMod n₂ := ZMod.chineseRemainder hcop
  rw [← Equiv.sum_comp e.symm.toEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
  set x : ZMod (n₁ * n₂) := e.symm.toEquiv (x₁, x₂)
  have hx : ((x.val : ZMod n₁), (x.val : ZMod n₂)) = (x₁, x₂) := by
    have := e.apply_symm_apply (x₁, x₂)
    change e x = (x₁, x₂) at this
    conv_lhs at this => rw [← ZMod.natCast_zmod_val x]
    rwa [map_natCast] at this
  have hmod₁ : (x.val : ℤ) ≡ (x₁.val : ℤ) [ZMOD (n₁ : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simpa using congrArg Prod.fst hx
  have hmod₂ : (x.val : ℤ) ≡ (x₂.val : ℤ) [ZMOD (n₂ : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simpa using congrArg Prod.snd hx
  rw [show ((n₂ : ℤ) * u₁ + (n₁ : ℤ) * u₂) * (x.val : ℤ) ^ 3 =
      (n₂ : ℤ) * (u₁ * (x.val : ℤ) ^ 3) + (n₁ : ℤ) * (u₂ * (x.val : ℤ) ^ 3) by ring,
    GaussSum.modAddExp_add, Nat.cast_mul]
  congr 1
  · rw [mul_comm (n₁ : ℤ) (n₂ : ℤ), modAddExp_mul_left_mul_right (by positivity)]
    exact GaussSum.modAddExp_congr (by positivity) ((Int.ModEq.refl u₁).mul (hmod₁.pow 3))
  · rw [modAddExp_mul_left_mul_right (by positivity)]
    exact GaussSum.modAddExp_congr (by positivity) ((Int.ModEq.refl u₂).mul (hmod₂.pow 3))

private lemma coprimeUnits_sum_crt {M : Type*} [CommSemiring M] {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hcop : Nat.Coprime n₁ n₂)
    (g : ℤ → M) (hg : ∀ u v : ℤ, u ≡ v [ZMOD ((n₁ * n₂ : ℕ) : ℤ)] → g u = g v) :
    ∑ u ∈ coprimeUnits (n₁ * n₂), g (u : ℤ) =
      ∑ u₁ ∈ coprimeUnits n₁, ∑ u₂ ∈ coprimeUnits n₂,
        g ((n₂ : ℤ) * (u₁ : ℤ) + (n₁ : ℤ) * (u₂ : ℤ)) := by
  let _ : NeZero n₁ := ⟨by omega⟩
  let _ : NeZero n₂ := ⟨by omega⟩
  let _ : NeZero (n₁ * n₂) := ⟨by positivity⟩
  rw [sum_coprimeUnits_eq_sum_units (n₁ * n₂) g hg]
  have hg₀ :
      ∑ u₁ ∈ coprimeUnits n₁, ∑ u₂ ∈ coprimeUnits n₂,
        g ((n₂ : ℤ) * (u₁ : ℤ) + (n₁ : ℤ) * (u₂ : ℤ)) =
      ∑ v₁ : (ZMod n₁)ˣ, ∑ v₂ : (ZMod n₂)ˣ,
        g ((n₂ : ℤ) * ((v₁ : ZMod n₁).val : ℤ) + (n₁ : ℤ) * ((v₂ : ZMod n₂).val : ℤ)) := by
    refine (sum_coprimeUnits_eq_sum_units n₁
      (fun z ↦ ∑ u₂ ∈ coprimeUnits n₂, g ((n₂ : ℤ) * z + (n₁ : ℤ) * (u₂ : ℤ))) ?_).trans
      (Finset.sum_congr rfl fun v₁ _ ↦ sum_coprimeUnits_eq_sum_units n₂ _ fun z₁ z₂ hz ↦
        hg _ _ (Int.ModEq.add rfl <| by
          obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hz
          exact Int.modEq_iff_dvd.mpr ⟨k, by push_cast; linear_combination (n₁ : ℤ) * hk⟩))
    intro z₁ z₂ hz
    refine Finset.sum_congr rfl fun u₂ _ ↦ hg _ _ (Int.ModEq.add ?_ rfl)
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hz
    exact Int.modEq_iff_dvd.mpr ⟨k, by push_cast; linear_combination (n₂ : ℤ) * hk⟩
  rw [hg₀, ← Fintype.sum_prod_type']
  let e := ZMod.chineseRemainder hcop
  let crtU : (ZMod (n₁ * n₂))ˣ ≃* (ZMod n₁)ˣ × (ZMod n₂)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  let bij : (ZMod n₁)ˣ × (ZMod n₂)ˣ ≃ (ZMod (n₁ * n₂))ˣ :=
    (Equiv.prodCongr (Equiv.mulLeft (ZMod.unitOfCoprime n₂ hcop.symm))
      (Equiv.mulLeft (ZMod.unitOfCoprime n₁ hcop))).trans crtU.symm.toEquiv
  rw [← Equiv.sum_comp bij]
  refine Finset.sum_congr rfl fun p _ ↦ hg _ _ ?_
  rw [← ZMod.intCast_eq_intCast_iff]
  apply e.injective
  have hprodU : ∀ (a : (ZMod n₁)ˣ) (b : (ZMod n₂)ˣ),
      (MulEquiv.prodUnits.symm (a, b) : ZMod n₁ × ZMod n₂) = ((a : ZMod n₁), (b : ZMod n₂)) :=
    fun _ _ ↦ rfl
  have he : e (bij p : ZMod (n₁ * n₂)) =
      ((n₂ : ZMod n₁) * (p.1 : ZMod n₁), (n₁ : ZMod n₂) * (p.2 : ZMod n₂)) := by
    simp [bij, crtU, hprodU]
  rw [show (((bij p : ZMod (n₁ * n₂)).val : ℤ) : ZMod (n₁ * n₂)) = (bij p : ZMod (n₁ * n₂)) by
    simp, he, map_intCast]
  ext <;> simp

/-- Multiplicativity of $T_a(n)$ on coprime moduli: $T_a(n_1 n_2) = T_a(n_1) T_a(n_2)$ whenever
$\gcd(n_1, n_2) = 1$. -/
theorem localExpSum_mul_of_coprime {a : ℤ} {n₁ n₂ : ℕ} (hcop : Nat.Coprime n₁ n₂) :
    localExpSum a (n₁ * n₂) = localExpSum a n₁ * localExpSum a n₂ := by
  rcases eq_or_ne n₁ 0 with rfl | hn₁0
  · simp
  rcases eq_or_ne n₂ 0 with rfl | hn₂0
  · simp
  apply Complex.ofReal_injective; push_cast
  rw [localExpSum_eq_sum_cubicExpSum, localExpSum_eq_sum_cubicExpSum,
    localExpSum_eq_sum_cubicExpSum]
  change ∑ u ∈ coprimeUnits (n₁ * n₂), _ = (∑ u₁ ∈ coprimeUnits n₁, _) * (∑ u₂ ∈ coprimeUnits n₂, _)
  rw [coprimeUnits_sum_crt (Nat.one_le_iff_ne_zero.mpr hn₁0) (Nat.one_le_iff_ne_zero.mpr hn₂0) hcop
    (fun z ↦ GaussSum.modAddExp ((n₁ * n₂ : ℕ) : ℤ) (-z * a) *
      GaussSum.cubicExpSum z (n₁ * n₂) ^ 3)]
  · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [cubicExpSum_crt_split _ _ hcop,
      show -((n₂ : ℤ) * (u₁ : ℤ) + (n₁ : ℤ) * (u₂ : ℤ)) * a =
        (n₂ : ℤ) * (-(u₁ : ℤ) * a) + (n₁ : ℤ) * (-(u₂ : ℤ) * a) by ring,
      GaussSum.modAddExp_add, Nat.cast_mul,
      show (n₁ : ℤ) * (n₂ : ℤ) = (n₂ : ℤ) * (n₁ : ℤ) by ring,
      modAddExp_mul_left_mul_right (by positivity),
      show (n₂ : ℤ) * (n₁ : ℤ) = (n₁ : ℤ) * (n₂ : ℤ) by ring,
      modAddExp_mul_left_mul_right (by positivity)]
    ring
  · intro u v huv
    rw [GaussSum.cubicExpSum_congr huv,
      GaussSum.modAddExp_congr (by positivity) (huv.neg.mul rfl)]

/-- Multiplicativity of the normalized local exponential sum $T^\natural_a(n)$ on coprime moduli. -/
theorem normedLocalExpSum_mul_of_coprime {a : ℤ} {n₁ n₂ : ℕ} (hcop : Nat.Coprime n₁ n₂) :
    normedLocalExpSum a (n₁ * n₂) = normedLocalExpSum a n₁ * normedLocalExpSum a n₂ := by
  rw [normedLocalExpSum_def, normedLocalExpSum_def, normedLocalExpSum_def,
    localExpSum_mul_of_coprime hcop, Nat.cast_mul]
  ring

private lemma sixCubesModCount_mul {q₁ q₂ d₁ d₂ : ℕ} [NeZero q₁] [NeZero q₂]
    [NeZero (q₁ * q₂)] (hd₁ : d₁ ∣ q₁) (hd₂ : d₂ ∣ q₂)
    (hcop : Nat.Coprime (q₁ * d₁) (q₂ * d₂)) :
    (Finset.univ.filter fun x : Fin 6 → ZMod (q₁ * q₂) ↦
        sixCubesForm x = 0 ∧
          ZMod.castHom (mul_dvd_mul hd₁ hd₂) (ZMod (d₁ * d₂))
            (sumThreeCubes (firstThree x)) = 0 ∧
          ZMod.castHom (mul_dvd_mul hd₁ hd₂) (ZMod (d₁ * d₂))
            (sumThreeCubes (lastThree x)) = 0).card =
      (Finset.univ.filter fun x : Fin 6 → ZMod q₁ ↦
          sixCubesForm x = 0 ∧
            ZMod.castHom hd₁ (ZMod d₁) (sumThreeCubes (firstThree x)) = 0 ∧
            ZMod.castHom hd₁ (ZMod d₁) (sumThreeCubes (lastThree x)) = 0).card *
      (Finset.univ.filter fun x : Fin 6 → ZMod q₂ ↦
          sixCubesForm x = 0 ∧
            ZMod.castHom hd₂ (ZMod d₂) (sumThreeCubes (firstThree x)) = 0 ∧
            ZMod.castHom hd₂ (ZMod d₂) (sumThreeCubes (lastThree x)) = 0).card := by
  let eQ := ZMod.chineseRemainder
    ((hcop.coprime_dvd_left (dvd_mul_right q₁ d₁)).coprime_dvd_right (dvd_mul_right q₂ d₂))
  let eD := ZMod.chineseRemainder
    ((hcop.coprime_dvd_left (dvd_mul_left d₁ q₁)).coprime_dvd_right (dvd_mul_left d₂ q₂))
  have hd12 : d₁ * d₂ ∣ q₁ * q₂ := mul_dvd_mul hd₁ hd₂
  have hcast_eq : ∀ z : ZMod (q₁ * q₂),
      eD (ZMod.castHom hd12 (ZMod (d₁ * d₂)) z) =
        (ZMod.castHom hd₁ (ZMod d₁) (eQ z).1, ZMod.castHom hd₂ (ZMod d₂) (eQ z).2) := fun z ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    conv_rhs => rw [← ZMod.natCast_zmod_val z]
    ext <;> simp only [map_natCast, Prod.fst_natCast, Prod.snd_natCast]
  have hpred : ∀ x : Fin 6 → ZMod (q₁ * q₂),
      (sixCubesForm x = 0 ∧
        ZMod.castHom hd12 (ZMod (d₁ * d₂)) (sumThreeCubes (firstThree x)) = 0 ∧
        ZMod.castHom hd12 (ZMod (d₁ * d₂)) (sumThreeCubes (lastThree x)) = 0) ↔
      (sixCubesForm (fun i ↦ (eQ (x i)).1) = 0 ∧
        ZMod.castHom hd₁ (ZMod d₁) (sumThreeCubes (firstThree fun i ↦ (eQ (x i)).1)) = 0 ∧
        ZMod.castHom hd₁ (ZMod d₁) (sumThreeCubes (lastThree fun i ↦ (eQ (x i)).1)) = 0) ∧
      (sixCubesForm (fun i ↦ (eQ (x i)).2) = 0 ∧
        ZMod.castHom hd₂ (ZMod d₂) (sumThreeCubes (firstThree fun i ↦ (eQ (x i)).2)) = 0 ∧
        ZMod.castHom hd₂ (ZMod d₂) (sumThreeCubes (lastThree fun i ↦ (eQ (x i)).2)) = 0) := by
    intro x
    have hF : eQ (sixCubesForm x) =
        (sixCubesForm (fun i ↦ (eQ (x i)).1), sixCubesForm (fun i ↦ (eQ (x i)).2)) := by
      ext <;> simp [sixCubesForm_def, sumThreeCubes_def, firstThree_apply, lastThree_apply]
    have hy : eD (ZMod.castHom hd12 (ZMod (d₁ * d₂)) (sumThreeCubes (firstThree x))) =
        (ZMod.castHom hd₁ (ZMod d₁) (sumThreeCubes (firstThree fun i ↦ (eQ (x i)).1)),
          ZMod.castHom hd₂ (ZMod d₂) (sumThreeCubes (firstThree fun i ↦ (eQ (x i)).2))) := by
      rw [hcast_eq]; ext <;> simp [sumThreeCubes_def, firstThree_apply]
    have hz : eD (ZMod.castHom hd12 (ZMod (d₁ * d₂)) (sumThreeCubes (lastThree x))) =
        (ZMod.castHom hd₁ (ZMod d₁) (sumThreeCubes (lastThree fun i ↦ (eQ (x i)).1)),
          ZMod.castHom hd₂ (ZMod d₂) (sumThreeCubes (lastThree fun i ↦ (eQ (x i)).2))) := by
      rw [hcast_eq]; ext <;> simp [sumThreeCubes_def, lastThree_apply]
    rw [← map_eq_zero_iff eQ eQ.injective, hF, Prod.ext_iff,
      ← map_eq_zero_iff eD eD.injective, hy, Prod.ext_iff,
      ← map_eq_zero_iff eD eD.injective, hz, Prod.ext_iff]
    dsimp only; tauto
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ ↦ (fun i ↦ (eQ (x i)).1, fun i ↦ (eQ (x i)).2)) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_product] at hx ⊢
    exact (hpred x).mp hx
  · intro x₁ _ x₂ _ heq; ext i; apply eQ.injective
    exact Prod.ext (congr_fun (congrArg Prod.fst heq) i) (congr_fun (congrArg Prod.snd heq) i)
  · rintro ⟨x₁, x₂⟩ hp
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp
    refine ⟨fun i ↦ eQ.symm (x₁ i, x₂ i), ?_, by simp [eQ.apply_symm_apply]⟩
    simp only [mem_filter, mem_univ, true_and]; rw [hpred]; simpa [eQ.apply_symm_apply] using hp

/-- Multiplicativity of $S^+_{\mathbf{0}}(n; d)$ on coprime pairs: if $n_1, n_2, d_1, d_2 \ge 1$
satisfy $\gcd(n_1 d_1, n_2 d_2) = 1$, then
$S^+_{\mathbf{0}}(n_1 n_2; d_1 d_2) = S^+_{\mathbf{0}}(n_1; d_1) S^+_{\mathbf{0}}(n_2; d_2)$. -/
theorem sixCubesLocalSum_mul_of_coprime {n₁ n₂ d₁ d₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (_hd₁ : 1 ≤ d₁) (_hd₂ : 1 ≤ d₂) (hcop : Nat.Coprime (n₁ * d₁) (n₂ * d₂)) :
    sixCubesLocalSum (n₁ * n₂) (d₁ * d₂) =
      sixCubesLocalSum n₁ d₁ * sixCubesLocalSum n₂ d₂ := by
  suffices h : ∀ N a₁ a₂ : ℕ, a₁ * a₂ = N → 1 ≤ a₁ → 1 ≤ a₂ →
      Nat.Coprime (a₁ * d₁) (a₂ * d₂) →
      sixCubesLocalSum (a₁ * a₂) (d₁ * d₂) =
        sixCubesLocalSum a₁ d₁ * sixCubesLocalSum a₂ d₂ from
    h (n₁ * n₂) n₁ n₂ rfl hn₁ hn₂ hcop
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro a₁ a₂ hN ha₁ ha₂ hcop_a
    have hcop_a12 : Nat.Coprime a₁ a₂ :=
      (hcop_a.coprime_dvd_left (dvd_mul_right a₁ d₁)).coprime_dvd_right (dvd_mul_right a₂ d₂)
    have hcop_d1a2 : Nat.Coprime d₁ a₂ :=
      (hcop_a.coprime_dvd_left (dvd_mul_left d₁ a₁)).coprime_dvd_right (dvd_mul_right a₂ d₂)
    have hcop_d2a1 : Nat.Coprime d₂ a₁ :=
      ((hcop_a.coprime_dvd_left (dvd_mul_right a₁ d₁)).coprime_dvd_right (dvd_mul_left d₂ a₂)).symm
    by_cases hd : d₁ ∣ a₁ ∧ d₂ ∣ a₂
    · let _ : NeZero a₁ := ⟨by omega⟩
      let _ : NeZero a₂ := ⟨by omega⟩
      let _ : NeZero (a₁ * a₂) := ⟨by positivity⟩
      have hmod :
          ∑ c ∈ (a₁ * a₂).divisors, ((c : ℝ) ^ 6)⁻¹ * sixCubesLocalSum c (d₁ * d₂) =
          (∑ b₁ ∈ a₁.divisors, ((b₁ : ℝ) ^ 6)⁻¹ * sixCubesLocalSum b₁ d₁) *
            (∑ b₂ ∈ a₂.divisors, ((b₂ : ℝ) ^ 6)⁻¹ * sixCubesLocalSum b₂ d₂) := by
        rw [← sum_divisors_sixCubesLocalSum_eq_card (mul_dvd_mul hd.1 hd.2),
          ← sum_divisors_sixCubesLocalSum_eq_card hd.1,
          ← sum_divisors_sixCubesLocalSum_eq_card hd.2,
          sixCubesModCount_mul hd.1 hd.2 hcop_a, Nat.cast_mul, Nat.cast_mul]
        ring
      have hdiv_prod :
          ∑ c ∈ (a₁ * a₂).divisors, ((c : ℝ) ^ 6)⁻¹ * sixCubesLocalSum c (d₁ * d₂) =
          ∑ p ∈ a₁.divisors ×ˢ a₂.divisors,
            (((p.1 * p.2 : ℕ) : ℝ) ^ 6)⁻¹ * sixCubesLocalSum (p.1 * p.2) (d₁ * d₂) := by
        rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image hcop_a12.mul_injOn_divisors]
      have hrhs_prod :
          (∑ b₁ ∈ a₁.divisors, ((b₁ : ℝ) ^ 6)⁻¹ * sixCubesLocalSum b₁ d₁) *
            (∑ b₂ ∈ a₂.divisors, ((b₂ : ℝ) ^ 6)⁻¹ * sixCubesLocalSum b₂ d₂) =
          ∑ p ∈ a₁.divisors ×ˢ a₂.divisors,
            (((p.1 * p.2 : ℕ) : ℝ) ^ 6)⁻¹ *
              (sixCubesLocalSum p.1 d₁ * sixCubesLocalSum p.2 d₂) := by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, ← Finset.sum_product']
        exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
      rw [hdiv_prod, hrhs_prod] at hmod
      have hmem_top : (a₁, a₂) ∈ a₁.divisors ×ˢ a₂.divisors :=
        Finset.mem_product.mpr ⟨Nat.mem_divisors_self a₁ (by omega),
          Nat.mem_divisors_self a₂ (by omega)⟩
      rw [← Finset.add_sum_erase _ _ hmem_top,
        ← Finset.add_sum_erase (a₁.divisors ×ˢ a₂.divisors) _ hmem_top] at hmod
      have herase :
          ∑ p ∈ (a₁.divisors ×ˢ a₂.divisors).erase (a₁, a₂),
            (((p.1 * p.2 : ℕ) : ℝ) ^ 6)⁻¹ * sixCubesLocalSum (p.1 * p.2) (d₁ * d₂) =
          ∑ p ∈ (a₁.divisors ×ˢ a₂.divisors).erase (a₁, a₂),
            (((p.1 * p.2 : ℕ) : ℝ) ^ 6)⁻¹ *
              (sixCubesLocalSum p.1 d₁ * sixCubesLocalSum p.2 d₂) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hne, hp_mem⟩ := Finset.mem_erase.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_mem
        have hdvd1 := (Nat.mem_divisors.mp hp1).1
        have hdvd2 := (Nat.mem_divisors.mp hp2).1
        have hb1_pos : 1 ≤ p.1 := Nat.pos_of_dvd_of_pos hdvd1 ha₁
        have hb2_pos : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hdvd2 ha₂
        have hle1 : p.1 ≤ a₁ := Nat.le_of_dvd ha₁ hdvd1
        have hle2 : p.2 ≤ a₂ := Nat.le_of_dvd ha₂ hdvd2
        have hlt : p.1 * p.2 < N := by
          rw [← hN]
          rcases eq_or_lt_of_le hle1 with h1 | h1
          · rw [h1]
            exact Nat.mul_lt_mul_of_pos_left
              (lt_of_le_of_ne hle2 fun h2 ↦ hne (Prod.ext h1 h2)) ha₁
          · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hb2_pos)
              (Nat.mul_le_mul_left a₁ hle2)
        rw [ih (p.1 * p.2) hlt p.1 p.2 rfl hb1_pos hb2_pos
          ((hcop_a.coprime_dvd_left (mul_dvd_mul hdvd1 dvd_rfl)).coprime_dvd_right
            (mul_dvd_mul hdvd2 dvd_rfl))]
      rw [herase] at hmod
      exact mul_left_cancel₀ (by positivity) (add_right_cancel hmod)
    · have hndvd : ¬ d₁ * d₂ ∣ a₁ * a₂ := fun h ↦ hd
        ⟨hcop_d1a2.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right d₁ d₂) h),
          hcop_d2a1.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left d₂ d₁) h)⟩
      rw [sixCubesLocalSum_eq_zero_of_not_dvd hndvd]
      rcases not_and_or.mp hd with hd1 | hd2
      · rw [sixCubesLocalSum_eq_zero_of_not_dvd hd1, zero_mul]
      · rw [sixCubesLocalSum_eq_zero_of_not_dvd hd2, mul_zero]

/-! ### 3. Generic Level-$d$ Bound (Lemma 2.3) -/

private lemma lcmFilter_eq_singleton_of_factorization_lt {n d : ℕ} (hn : 1 ≤ n) (_hd : 1 ≤ d)
    (hdn : d ∣ n) (hval : ∀ p : ℕ, p.Prime → p ∣ n → d.factorization p < n.factorization p) :
    lcmFilter n d = {n} := by
  ext m; simp only [lcmFilter, mem_filter, mem_Icc, mem_singleton]
  refine ⟨fun ⟨⟨hm1, _⟩, hlcm⟩ ↦ ?_,
    fun hm ↦ by subst hm; exact ⟨⟨hn, le_rfl⟩, Nat.lcm_eq_left hdn⟩⟩
  subst hlcm
  refine Nat.eq_of_factorization_eq (by omega) (Nat.lcm_ne_zero (by omega) (by omega)) fun p ↦ ?_
  have hfac : (Nat.lcm m d).factorization p = max (m.factorization p) (d.factorization p) := by
    rw [Nat.factorization_lcm (by omega) (by omega), Finsupp.sup_apply]
  by_cases hp0 : (Nat.lcm m d).factorization p = 0
  · rw [hfac] at hp0 ⊢; omega
  · have hp_mem : p ∈ (Nat.lcm m d).primeFactors :=
      Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr hp0
    have hlt := hval p (Nat.prime_of_mem_primeFactors hp_mem) (Nat.dvd_of_mem_primeFactors hp_mem)
    rw [hfac] at hlt ⊢; omega

private lemma lcmFilter_one_right {n : ℕ} (hn : 1 ≤ n) : lcmFilter n 1 = {n} := by
  ext m; simp only [lcmFilter, mem_filter, mem_Icc, Nat.lcm_one_right, mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ hn, h ▸ le_rfl⟩, h⟩⟩

private def shiftZModUnit {n d : ℕ} [NeZero n] (hn : 1 ≤ n) (_hd : 1 ≤ d) (hdn : d ∣ n)
    (hval : ∀ p : ℕ, p.Prime → p ∣ n → d.factorization p < n.factorization p)
    {ε : ℤ} (hε : ε * ε = 1) (v : ℕ) : (ZMod n)ˣ ≃ (ZMod n)ˣ := by
  set q := n / d with hq_def
  have hcop_shift : ∀ (u : (ZMod n)ˣ) (s : ℤ),
      Nat.Coprime (((ε : ZMod n) * (u : ZMod n) + s * (q : ZMod n)).val) n := by
    intro u s
    set w : ZMod n := (ε : ZMod n) * (u : ZMod n) + s * (q : ZMod n)
    by_contra hncop
    obtain ⟨p, hp, hpw, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
    have hpq : p ∣ q := by
      have hlt := hval p hp hpn
      have hdiv_ne : q ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨by omega, Nat.le_of_dvd hn hdn⟩
      rw [hp.dvd_iff_one_le_factorization hdiv_ne, hq_def, Nat.factorization_div hdn,
        Finsupp.tsub_apply]; omega
    have hcast_p : ZMod.castHom hpn (ZMod p) w = 0 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val w]
      rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff _ p).mpr hpw
    have hq0 : ZMod.castHom hpn (ZMod p) (q : ZMod n) = 0 := by
      rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff _ p).mpr hpq
    rw [show ZMod.castHom hpn (ZMod p) w =
        (ε : ZMod p) * ZMod.castHom hpn (ZMod p) (u : ZMod n) by
      simp [w, map_add, map_mul, hq0]] at hcast_p
    have hu0 : ZMod.castHom hpn (ZMod p) (u : ZMod n) = 0 := by
      have := congrArg ((ε : ZMod p) * ·) hcast_p
      simpa only [← mul_assoc, ← Int.cast_mul, hε, Int.cast_one, one_mul, mul_zero] using this
    have hp_u : p ∣ (u : ZMod n).val := by
      conv_lhs at hu0 => rw [← ZMod.natCast_zmod_val (u : ZMod n)]
      rw [map_natCast] at hu0; exact (ZMod.natCast_eq_zero_iff _ p).mp hu0
    exact hp.not_dvd_one ((ZMod.val_coe_unit_coprime u).gcd_eq_one ▸ Nat.dvd_gcd hp_u hpn)
  exact
    { toFun := fun u ↦ ZMod.unitOfCoprime _ (hcop_shift u (v : ℤ))
      invFun := fun u ↦ ZMod.unitOfCoprime _ (hcop_shift u (-(ε * (v : ℤ))))
      left_inv := fun u ↦ Units.ext <| by
        simp only [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
        calc (ε : ZMod n) * ((ε : ZMod n) * (u : ZMod n) + ((v : ℤ) : ZMod n) * (q : ZMod n)) +
              ((-(ε * (v : ℤ)) : ℤ) : ZMod n) * (q : ZMod n)
            = ((ε * ε : ℤ) : ZMod n) * (u : ZMod n) := by push_cast; ring
          _ = (u : ZMod n) := by rw [hε]; simp
      right_inv := fun u ↦ Units.ext <| by
        simp only [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
        calc (ε : ZMod n) *
              ((ε : ZMod n) * (u : ZMod n) + ((-(ε * (v : ℤ)) : ℤ) : ZMod n) * (q : ZMod n)) +
              ((v : ℤ) : ZMod n) * (q : ZMod n)
            = ((ε * ε : ℤ) : ZMod n) * (u : ZMod n) +
                (1 - ((ε * ε : ℤ) : ZMod n)) * ((v : ℤ) : ZMod n) * (q : ZMod n) := by
                push_cast; ring
          _ = (u : ZMod n) := by rw [hε]; simp }

private lemma shiftZModUnit_coe {n d : ℕ} [NeZero n] (hn : 1 ≤ n) (hd : 1 ≤ d) (hdn : d ∣ n)
    (hval : ∀ p : ℕ, p.Prime → p ∣ n → d.factorization p < n.factorization p)
    {ε : ℤ} (hε : ε * ε = 1) (v : ℕ) (u : (ZMod n)ˣ) :
    (shiftZModUnit hn hd hdn hval hε v u : ZMod n) =
      (ε : ZMod n) * (u : ZMod n) + (v : ZMod n) * ((n / d : ℕ) : ZMod n) := by
  simp [shiftZModUnit]

private lemma modSixBox_sum_eq_mul_modThreeBox (n d : ℕ) (m : ℤ) (u : ℤ) :
    ∑ x ∈ modSixBox n d, GaussSum.modAddExp m (u * sixCubesForm (fun i ↦ (x i : ℤ))) =
      (∑ y ∈ modThreeBox n d, GaussSum.modAddExp m (u * sumThreeCubes (fun i ↦ (y i : ℤ)))) *
      (∑ z ∈ modThreeBox n d,
        GaussSum.modAddExp m ((-1 : ℤ) * u * sumThreeCubes (fun i ↦ (z i : ℤ)))) := by
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, ← Finset.sum_product']
  refine (Finset.sum_bij (fun (p : (Fin 3 → ℕ) × (Fin 3 → ℕ)) _ ↦ appendThree p.1 p.2)
    ?_ ?_ ?_ ?_).symm
  · rintro ⟨y, z⟩ hp
    simp only [mem_product, modThreeBox, mem_filter, Fintype.mem_piFinset, mem_range] at hp
    simp only [modSixBox, mem_filter, Fintype.mem_piFinset, mem_range]
    have hf : (firstThree fun i ↦ ((appendThree y z i : ℕ) : ℤ)) = fun i ↦ (y i : ℤ) := by
      ext i; simp
    have hl : (lastThree fun i ↦ ((appendThree y z i : ℕ) : ℤ)) = fun i ↦ (z i : ℤ) := by
      ext i; simp
    exact ⟨fun r ↦ Fin.addCases (m := 3) (n := 3) (motive := fun r ↦ appendThree y z r < n)
      (fun i ↦ by simpa using hp.1.1 i) (fun k ↦ by simpa [Fin.natAdd_eq_addNat] using hp.2.1 k) r,
      by simpa [hf] using hp.1.2, by simpa [hl] using hp.2.2⟩
  · rintro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ heq
    exact Prod.ext (by simpa using congrArg firstThree heq) (by simpa using congrArg lastThree heq)
  · intro x hx
    simp only [modSixBox, mem_filter, Fintype.mem_piFinset, mem_range] at hx
    exact ⟨(firstThree x, lastThree x), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        by simpa [firstThree_apply] using hx.1 _, by simpa [firstThree_def] using hx.2.1⟩,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k ↦
        by simpa [lastThree_apply] using hx.1 _, by simpa [lastThree_def] using hx.2.2⟩⟩,
      appendThree_firstThree_lastThree x⟩
  · rintro ⟨y, z⟩ _
    rw [← GaussSum.modAddExp_add]; congr 1
    have hf : (firstThree fun i ↦ ((appendThree y z i : ℕ) : ℤ)) = fun i ↦ (y i : ℤ) := by
      ext i; simp
    have hl : (lastThree fun i ↦ ((appendThree y z i : ℕ) : ℤ)) = fun i ↦ (z i : ℤ) := by
      ext i; simp
    rw [sixCubesForm_def, hf, hl]; ring

private lemma sum_piFinset_modAddExp_sumThreeCubes (n : ℕ) (z : ℤ) :
    ∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range n),
      GaussSum.modAddExp (n : ℤ) (z * sumThreeCubes (fun i ↦ (y i : ℤ))) =
    GaussSum.cubicExpSum z n ^ 3 := by
  have hterm : ∀ y : Fin 3 → ℕ,
      GaussSum.modAddExp (n : ℤ) (z * sumThreeCubes (fun i ↦ (y i : ℤ))) =
        ∏ i : Fin 3, GaussSum.modAddExp (n : ℤ) (z * (y i : ℤ) ^ 3) := fun y ↦ by
    rw [Fin.prod_univ_three, ← GaussSum.modAddExp_add, ← GaussSum.modAddExp_add]
    congr 1; simp only [sumThreeCubes_def]; ring
  simp_rw [hterm]
  rw [← Finset.prod_univ_sum (t := fun _ : Fin 3 ↦ Finset.range n)
      (f := fun _ k ↦ GaussSum.modAddExp (n : ℤ) (z * (k : ℤ) ^ 3)),
    Fin.prod_univ_three, ← GaussSum.cubicExpSum_def]
  ring

private lemma sixCubesLocalSum_one_eq_sum_coprimeUnits_norm_sq {n : ℕ} (hn : 1 ≤ n) :
    sixCubesLocalSum n 1 =
      ∑ u ∈ coprimeUnits n,
        ‖∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range n),
          GaussSum.modAddExp (n : ℤ) ((u : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ)))‖ ^ 2 := by
  apply Complex.ofReal_injective; push_cast; rw [coe_sixCubesLocalSum]
  change ∑ m ∈ lcmFilter n 1, ∑ u ∈ coprimeUnits m, ∑ x ∈ modSixBox n 1, _ = _
  rw [lcmFilter_one_right hn, Finset.sum_singleton]
  simp_rw [modSixBox_sum_eq_mul_modThreeBox]
  have hbox1 : modThreeBox n 1 = Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range n) := by
    ext y; simp [modThreeBox]
  rw [hbox1]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Complex.mul_conj', map_sum]; congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [GaussSum.modAddExp_def, GaussSum.modAddExp_def, ← Complex.exp_conj]
  congr 1; simp [Complex.conj_ofReal, map_ofNat]

/-- Representation of $S^+_{\mathbf{0}}(n; 1)$ as a sixth-moment sum of cubic exponential sums
over $(\mathbb{Z}/n\mathbb{Z})^\times$ for $n \ge 1$. -/
theorem sixCubesLocalSum_one_eq_sum_cubicExpSum {n : ℕ} (hn : 1 ≤ n) :
    sixCubesLocalSum n 1 =
      ∑ u ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
        ‖GaussSum.cubicExpSum (u : ℤ) n‖ ^ 6 := by
  change sixCubesLocalSum n 1 = ∑ u ∈ coprimeUnits n, _
  rw [sixCubesLocalSum_one_eq_sum_coprimeUnits_norm_sq hn]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sum_piFinset_modAddExp_sumThreeCubes, norm_pow]; ring

private noncomputable def unitCubicBoxSum (n : ℕ) (u : (ZMod n)ˣ) : ℂ :=
  ∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range n),
    GaussSum.modAddExp (n : ℤ) (((u : ZMod n).val : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ)))

private noncomputable def shiftedCubicBoxSum (n d : ℕ) (ε : ℤ) (v : ℕ) (u : (ZMod n)ˣ) : ℂ :=
  ∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range n),
    GaussSum.modAddExp (n : ℤ)
      (ε * ((u : ZMod n).val : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ))) *
      GaussSum.modAddExp (d : ℤ) ((v : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ)))

private lemma sixCubesLocalSum_one_eq_sum_norm_sq {n : ℕ} [NeZero n] (hn : 1 ≤ n) :
    sixCubesLocalSum n 1 = ∑ u : (ZMod n)ˣ, ‖unitCubicBoxSum n u‖ ^ 2 := by
  rw [sixCubesLocalSum_one_eq_sum_coprimeUnits_norm_sq hn]
  exact sum_coprimeUnits_eq_sum_units n
    (fun z ↦ ‖∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range n),
      GaussSum.modAddExp (n : ℤ) (z * sumThreeCubes (fun i ↦ (y i : ℤ)))‖ ^ 2)
    fun _ _ huv ↦ by
      rw [Finset.sum_congr rfl fun _ _ ↦ GaussSum.modAddExp_congr (by positivity) (huv.mul rfl)]

private lemma shiftedCubicBoxSum_eq {n d : ℕ} [NeZero n] (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdn : d ∣ n) (hval : ∀ p : ℕ, p.Prime → p ∣ n → d.factorization p < n.factorization p)
    {ε : ℤ} (hε : ε * ε = 1) (v : ℕ) (u : (ZMod n)ˣ) :
    shiftedCubicBoxSum n d ε v u = unitCubicBoxSum n (shiftZModUnit hn hd hdn hval hε v u) := by
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  set q := n / d
  have hqn : (q : ℤ) * (d : ℤ) = (n : ℤ) := by exact_mod_cast Nat.div_mul_cancel hdn
  have hd_exp : GaussSum.modAddExp (d : ℤ) ((v : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ))) =
      GaussSum.modAddExp (n : ℤ) ((q : ℤ) * (v : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ))) := by
    rw [← hqn, mul_assoc (q : ℤ) (v : ℤ),
      modAddExp_mul_left_mul_right (by
        have : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hn hdn) hd; positivity)]
  rw [hd_exp, ← GaussSum.modAddExp_add]
  refine GaussSum.modAddExp_congr (by positivity) ?_
  rw [← add_mul]; refine Int.ModEq.mul ?_ rfl
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, shiftZModUnit_coe hn hd hdn hval hε v u]
  ring

private lemma detect_modThreeBox_sum {n d : ℕ} (hd : 1 ≤ d) (ε : ℤ) (u : (ZMod n)ˣ) :
    (d : ℂ) * ∑ y ∈ modThreeBox n d,
        GaussSum.modAddExp (n : ℤ)
          (ε * ((u : ZMod n).val : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ))) =
      ∑ v ∈ Finset.range d, shiftedCubicBoxSum n d ε v u := by
  simp only [shiftedCubicBoxSum, Finset.sum_comm (s := Finset.range d), ← Finset.mul_sum,
    sum_range_modAddExp_mul hd, mul_ite, mul_zero, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, mul_comm _ (d : ℂ)]
  rfl

private lemma d_sq_mul_sixCubesLocalSum_eq {n d : ℕ} [NeZero n] (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdn : d ∣ n) (hval : ∀ p : ℕ, p.Prime → p ∣ n → d.factorization p < n.factorization p) :
    (((d : ℝ) ^ 2 * sixCubesLocalSum n d : ℝ) : ℂ) =
      ∑ v₁ ∈ Finset.range d, ∑ v₂ ∈ Finset.range d, ∑ u : (ZMod n)ˣ,
        shiftedCubicBoxSum n d 1 v₁ u * shiftedCubicBoxSum n d (-1) v₂ u := by
  push_cast; rw [coe_sixCubesLocalSum]
  change (d : ℂ) ^ 2 * ∑ m ∈ lcmFilter n d, ∑ u ∈ coprimeUnits m, ∑ x ∈ modSixBox n d, _ = _
  have hu_eq :
      (∑ u ∈ coprimeUnits n, ∑ x ∈ modSixBox n d,
        GaussSum.modAddExp (n : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ (x i : ℤ)))) =
      ∑ u : (ZMod n)ˣ, ∑ x ∈ modSixBox n d,
        GaussSum.modAddExp (n : ℤ)
          (((u : ZMod n).val : ℤ) * sixCubesForm (fun i ↦ (x i : ℤ))) :=
    sum_coprimeUnits_eq_sum_units n
      (fun z ↦ ∑ x ∈ modSixBox n d,
        GaussSum.modAddExp (n : ℤ) (z * sixCubesForm (fun i ↦ (x i : ℤ))))
      fun _ _ huv ↦ Finset.sum_congr rfl fun _ _ ↦
        GaussSum.modAddExp_congr (by positivity) (huv.mul rfl)
  rw [lcmFilter_eq_singleton_of_factorization_lt hn hd hdn hval, Finset.sum_singleton,
    hu_eq, Finset.mul_sum]
  have hper_u : ∀ u : (ZMod n)ˣ,
      (d : ℂ) ^ 2 * ∑ x ∈ modSixBox n d,
        GaussSum.modAddExp (n : ℤ)
          (((u : ZMod n).val : ℤ) * sixCubesForm (fun i ↦ (x i : ℤ))) =
      ∑ v₁ ∈ Finset.range d, ∑ v₂ ∈ Finset.range d,
        shiftedCubicBoxSum n d 1 v₁ u * shiftedCubicBoxSum n d (-1) v₂ u := fun u ↦ by
    rw [modSixBox_sum_eq_mul_modThreeBox,
      show (d : ℂ) ^ 2 *
          ((∑ y ∈ modThreeBox n d,
              GaussSum.modAddExp (n : ℤ)
                (((u : ZMod n).val : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ)))) *
            ∑ z ∈ modThreeBox n d,
              GaussSum.modAddExp (n : ℤ)
                ((-1 : ℤ) * ((u : ZMod n).val : ℤ) * sumThreeCubes (fun i ↦ (z i : ℤ)))) =
        ((d : ℂ) * ∑ y ∈ modThreeBox n d,
          GaussSum.modAddExp (n : ℤ)
            ((1 : ℤ) * ((u : ZMod n).val : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ)))) *
        ((d : ℂ) * ∑ z ∈ modThreeBox n d,
          GaussSum.modAddExp (n : ℤ)
            ((-1 : ℤ) * ((u : ZMod n).val : ℤ) * sumThreeCubes (fun i ↦ (z i : ℤ)))) by
        simp only [one_mul]; ring,
      detect_modThreeBox_sum hd 1 u, detect_modThreeBox_sum hd (-1) u, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hper_u]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma mul_le_add_sq_div_two (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  linarith [sq_nonneg (a - b)]

/-- Generic level-$d$ bound: if $n, d \ge 1$ and $v_p(d) < v_p(n)$ for every prime $p \mid n$,
then $|S^+_{\mathbf{0}}(n; d)| \le |S^+_{\mathbf{0}}(n; 1)|$. -/
theorem abs_sixCubesLocalSum_le_one {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hval : ∀ p : ℕ, p.Prime → p ∣ n → d.factorization p < n.factorization p) :
    |sixCubesLocalSum n d| ≤ |sixCubesLocalSum n 1| := by
  rw [abs_of_nonneg (sixCubesLocalSum_nonneg n d), abs_of_nonneg (sixCubesLocalSum_nonneg n 1)]
  by_cases hdn : d ∣ n
  · let _ : NeZero n := ⟨by omega⟩
    have h1sq : (1 : ℤ) * 1 = 1 := rfl
    have hm1sq : (-1 : ℤ) * (-1) = 1 := rfl
    have hd_sq : (d : ℝ) ^ 2 * sixCubesLocalSum n d ≤ (d : ℝ) ^ 2 * sixCubesLocalSum n 1 := by
      calc (d : ℝ) ^ 2 * sixCubesLocalSum n d
          ≤ ‖(((d : ℝ) ^ 2 * sixCubesLocalSum n d : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real]; exact le_abs_self _
        _ = ‖∑ v₁ ∈ Finset.range d, ∑ v₂ ∈ Finset.range d, ∑ u : (ZMod n)ˣ,
              shiftedCubicBoxSum n d 1 v₁ u * shiftedCubicBoxSum n d (-1) v₂ u‖ := by
            rw [d_sq_mul_sixCubesLocalSum_eq hn hd hdn hval]
        _ ≤ ∑ _v₁ ∈ Finset.range d, ∑ _v₂ ∈ Finset.range d, sixCubesLocalSum n 1 := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v₁ _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun v₂ _ ↦ ?_))
            calc ‖∑ u : (ZMod n)ˣ,
                    shiftedCubicBoxSum n d 1 v₁ u * shiftedCubicBoxSum n d (-1) v₂ u‖
                ≤ ∑ u : (ZMod n)ˣ,
                    ‖shiftedCubicBoxSum n d 1 v₁ u * shiftedCubicBoxSum n d (-1) v₂ u‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ u : (ZMod n)ˣ,
                    (‖unitCubicBoxSum n (shiftZModUnit hn hd hdn hval h1sq v₁ u)‖ ^ 2 +
                      ‖unitCubicBoxSum n (shiftZModUnit hn hd hdn hval hm1sq v₂ u)‖ ^ 2) / 2 := by
                  refine Finset.sum_le_sum fun u _ ↦ ?_
                  rw [shiftedCubicBoxSum_eq hn hd hdn hval h1sq v₁ u,
                    shiftedCubicBoxSum_eq hn hd hdn hval hm1sq v₂ u, norm_mul]
                  exact mul_le_add_sq_div_two _ _
              _ = sixCubesLocalSum n 1 := by
                  rw [← Finset.sum_div, Finset.sum_add_distrib,
                    Equiv.sum_comp (shiftZModUnit hn hd hdn hval h1sq v₁)
                      (fun w ↦ ‖unitCubicBoxSum n w‖ ^ 2),
                    Equiv.sum_comp (shiftZModUnit hn hd hdn hval hm1sq v₂)
                      (fun w ↦ ‖unitCubicBoxSum n w‖ ^ 2),
                    ← sixCubesLocalSum_one_eq_sum_norm_sq hn]
                  linarith
        _ = (d : ℝ) ^ 2 * sixCubesLocalSum n 1 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    exact le_of_mul_le_mul_left hd_sq (by positivity)
  · rw [sixCubesLocalSum_eq_zero_of_not_dvd hdn]
    exact sixCubesLocalSum_nonneg n 1

/-! ### 4. Dyadic Averaging Bound for $S^+_{\mathbf{0}}(n; d)$ (Lemma 2.4) -/

private lemma card_coprimeUnits_le_totient (m : ℕ) : (coprimeUnits m).card ≤ m.totient := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [coprimeUnits]
  · rw [Nat.totient_eq_card_coprime]
    refine Finset.card_le_card_of_injOn (fun u ↦ if u = m then 0 else u) (fun u hu ↦ ?_)
      (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
    · simp only [coprimeUnits, mem_coe, mem_filter, mem_Icc] at hu ⊢
      split_ifs with hum
      · subst hum
        have hm1 : u = 1 := by simpa [Nat.coprime_self] using hu.2
        subst hm1
        exact ⟨Finset.mem_range.mpr zero_lt_one, (Nat.coprime_zero_right 1).mpr rfl⟩
      · exact ⟨Finset.mem_range.mpr (lt_of_le_of_ne hu.1.2 hum), hu.2.symm⟩
    · simp only [coprimeUnits, mem_coe, mem_filter, mem_Icc] at hu₁ hu₂
      dsimp only at heq; split_ifs at heq <;> omega

private lemma abs_sixCubesLocalSum_self_le (e : ℕ) (he : 1 ≤ e) :
    |sixCubesLocalSum e e| ≤ (e : ℝ) ^ 7 := by
  rw [abs_of_nonneg (sixCubesLocalSum_nonneg e e)]
  refine (le_abs_self _).trans_eq (Complex.norm_real _).symm |>.trans ?_
  rw [coe_sixCubesLocalSum]
  change ‖∑ m ∈ lcmFilter e e, ∑ u ∈ coprimeUnits m, ∑ x ∈ modSixBox e e, _‖ ≤ _
  have hsub : lcmFilter e e ⊆ e.divisors := fun m hm ↦ by
    simp only [lcmFilter, mem_filter, mem_Icc] at hm
    exact Nat.mem_divisors.mpr ⟨hm.2 ▸ Nat.dvd_lcm_left m e, by omega⟩
  have hinner : ∀ m ∈ lcmFilter e e,
      ‖∑ u ∈ coprimeUnits m, ∑ x ∈ modSixBox e e,
        GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ (x i : ℤ)))‖ ≤
      (m.totient : ℝ) * (e : ℝ) ^ 6 := fun m _ ↦
    (norm_sum_le _ _).trans <| calc
      ∑ u ∈ coprimeUnits m, ‖∑ x ∈ modSixBox e e,
          GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ (x i : ℤ)))‖
        ≤ ∑ _u ∈ coprimeUnits m, (e : ℝ) ^ 6 := Finset.sum_le_sum fun u _ ↦ (norm_sum_le _ _).trans
          (calc ∑ _x ∈ modSixBox e e, ‖GaussSum.modAddExp _ _‖
              = ((modSixBox e e).card : ℝ) := by simp [GaussSum.norm_modAddExp]
            _ ≤ ((Fintype.piFinset fun _ : Fin 6 ↦ Finset.range e).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            _ = (e : ℝ) ^ 6 := by simp [Fintype.card_piFinset])
      _ ≤ (m.totient : ℝ) * (e : ℝ) ^ 6 := by
          rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast card_coprimeUnits_le_totient m
  calc ‖∑ m ∈ lcmFilter e e, ∑ u ∈ coprimeUnits m, ∑ x ∈ modSixBox e e,
          GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ (x i : ℤ)))‖
      ≤ ∑ m ∈ lcmFilter e e, (m.totient : ℝ) * (e : ℝ) ^ 6 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hinner)
    _ ≤ ∑ m ∈ e.divisors, (m.totient : ℝ) * (e : ℝ) ^ 6 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (∑ m ∈ e.divisors, (m.totient : ℝ)) * (e : ℝ) ^ 6 := (Finset.sum_mul _ _ _).symm
    _ = (e : ℝ) ^ 7 := by
        have htot : ∑ m ∈ e.divisors, (m.totient : ℝ) = (e : ℝ) := by
          exact_mod_cast Nat.sum_totient e
        rw [htot]; ring

private def eqFactorPart (n d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p ↦ n.factorization p = d.factorization p),
    p ^ d.factorization p

private lemma eqFactorPart_dvd {n d : ℕ} (hd : 1 ≤ d) : eqFactorPart n d ∣ d := by
  rw [eqFactorPart]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : d ≠ 0),
    Nat.prod_factorization_eq_prod_primeFactors]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

private lemma eqFactorPart_pos (n d : ℕ) : 1 ≤ eqFactorPart n d :=
  Nat.one_le_iff_ne_zero.mpr <| Nat.ne_of_gt <| Finset.prod_pos fun _ hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

private lemma eqFactorPart_factorization {n d p : ℕ} (hp : p.Prime) :
    (eqFactorPart n d).factorization p =
      if p ∈ d.primeFactors ∧ n.factorization p = d.factorization p then d.factorization p
      else 0 := by
  have hnz : ∀ q ∈ d.primeFactors.filter (fun q ↦ n.factorization q = d.factorization q),
      q ^ d.factorization q ≠ 0 := fun q hq ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  rw [eqFactorPart, Nat.factorization_prod hnz]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases hmem : p ∈ d.primeFactors.filter (fun q ↦ n.factorization q = d.factorization q)
  · rw [Finset.sum_eq_single p]
    · rw [Nat.factorization_pow_self hp, ite_eq_left (Finset.mem_filter.mp hmem)]
    · intro q hq hqp
      simp [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).factorization_pow, hqp]
    · exact fun hnp ↦ (hnp hmem).elim
  · rw [Finset.sum_eq_zero]
    · split_ifs with hc
      · exact (hmem (Finset.mem_filter.mpr hc)).elim
      · rfl
    · intro q hq
      simp [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).factorization_pow,
        show q ≠ p from fun heq ↦ hmem (heq ▸ hq)]

private lemma abs_sixCubesLocalSum_le_max_factor {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdn : d ∣ n) :
    let e := eqFactorPart n d
    |sixCubesLocalSum n d| ≤ (e : ℝ) ^ 7 * |sixCubesLocalSum (n / e) 1| := by
  set e := eqFactorPart n d
  have hed : e ∣ d := eqFactorPart_dvd hd
  have hen : e ∣ n := dvd_trans hed hdn
  have he1 : 1 ≤ e := eqFactorPart_pos n d
  set f := n / e; set df := d / e
  have hf1 : 1 ≤ f := Nat.div_pos (Nat.le_of_dvd hn hen) he1
  have hdf1 : 1 ≤ df := Nat.div_pos (Nat.le_of_dvd hd hed) he1
  have hpe : ∀ p, p.Prime → p ∣ e →
      n.factorization p = d.factorization p ∧ e.factorization p = d.factorization p :=
    fun p hp hpe' ↦ by
      have hpos : 1 ≤ e.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hpe'
      have hmem : p ∈ d.primeFactors ∧ n.factorization p = d.factorization p := by
        by_contra hc; rw [eqFactorPart_factorization hp, ite_eq_right hc] at hpos; omega
      exact ⟨hmem.2, by rw [eqFactorPart_factorization hp, ite_eq_left hmem]⟩
  have hcop_ef : Nat.Coprime e f := Nat.coprime_of_dvd' fun p hp hpe' hpf ↦ by
    have ⟨hn_eq, he_eq⟩ := hpe p hp hpe'
    have hfac : f.factorization p = n.factorization p - e.factorization p := by
      rw [Nat.factorization_div hen, Finsupp.tsub_apply]
    have hpf1 : 1 ≤ f.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hpf
    omega
  have hcop_edf : Nat.Coprime e df := Nat.coprime_of_dvd' fun p hp hpe' hpdf ↦ by
    have ⟨_, he_eq⟩ := hpe p hp hpe'
    have hfac : df.factorization p = d.factorization p - e.factorization p := by
      rw [Nat.factorization_div hed, Finsupp.tsub_apply]
    have hpf1 : 1 ≤ df.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hpdf
    omega
  have hval : ∀ p : ℕ, p.Prime → p ∣ f → df.factorization p < f.factorization p := fun p hp hpf ↦ by
    have hpe0 : e.factorization p = 0 := by
      by_contra hne
      exact hp.not_dvd_one (hcop_ef.gcd_eq_one ▸ Nat.dvd_gcd
        ((hp.dvd_iff_one_le_factorization (by omega)).mpr (by omega)) hpf)
    rw [Nat.factorization_div hed, Finsupp.tsub_apply, hpe0, Nat.sub_zero,
      Nat.factorization_div hen, Finsupp.tsub_apply, hpe0, Nat.sub_zero]
    have hle := (Nat.factorization_prime_le_iff_dvd (by omega) (by omega)).mpr hdn p hp
    have hne : n.factorization p ≠ d.factorization p := fun heq ↦ by
      by_cases hpd : p ∣ d
      · have hmem : p ∈ d.primeFactors ∧ n.factorization p = d.factorization p :=
          ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩, heq⟩
        have hd1 : 1 ≤ d.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hpd
        rw [eqFactorPart_factorization hp, ite_eq_left hmem] at hpe0; omega
      · have hd0 : d.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpd
        have hf1' : 1 ≤ f.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hpf
        have hf_eq : f.factorization p = n.factorization p := by
          rw [Nat.factorization_div hen, Finsupp.tsub_apply, hpe0, Nat.sub_zero]
        omega
    omega
  calc |sixCubesLocalSum n d|
      = |sixCubesLocalSum (e * f) (e * df)| := by
        rw [Nat.mul_div_cancel' hen, Nat.mul_div_cancel' hed]
    _ = |sixCubesLocalSum e e * sixCubesLocalSum f df| := by
          rw [sixCubesLocalSum_mul_of_coprime he1 hf1 he1 hdf1
            ((hcop_ef.mul_right hcop_edf).mul_left (hcop_ef.mul_right hcop_edf))]
    _ = |sixCubesLocalSum e e| * |sixCubesLocalSum f df| := abs_mul _ _
    _ ≤ (e : ℝ) ^ 7 * |sixCubesLocalSum f 1| := mul_le_mul (abs_sixCubesLocalSum_self_le e he1)
          (abs_sixCubesLocalSum_le_one hf1 hdf1 hval) (abs_nonneg _) (by positivity)

/-- Dyadic divisor reduction for `sixCubesLocalSum`:
$\sum_{N \le n < 2N} n^{-6} |S^+_{\mathbf{0}}(n; d)| \le d \sum_{a \mid d,\, N \le a b < 2N}
b^{-6} |S^+_{\mathbf{0}}(b; 1)|$. -/
theorem sum_Ico_sixCubesLocalSum_le_divisor_sum {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) :
    ∑ n ∈ Finset.Ico N (2 * N), ((n : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum n d| ≤
      (d : ℝ) * ∑ p ∈ (d.divisors ×ˢ Finset.Ico 1 (2 * N)).filter
          (fun p ↦ N ≤ p.1 * p.2 ∧ p.1 * p.2 < 2 * N),
        ((p.2 : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum p.2 1| := by
  let S := (d.divisors ×ˢ Finset.Ico 1 (2 * N)).filter
    (fun p ↦ N ≤ p.1 * p.2 ∧ p.1 * p.2 < 2 * N)
  have hterm : ∀ n ∈ Finset.Ico N (2 * N),
      ((n : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum n d| ≤
      ∑ p ∈ S.filter (fun p ↦ p.1 * p.2 = n),
        (d : ℝ) * (((p.2 : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum p.2 1|) := by
    intro n hn
    have hn1 : 1 ≤ n := hN.trans (Finset.mem_Ico.mp hn).1
    by_cases hdn : d ∣ n
    · set e := eqFactorPart n d
      have hed : e ∣ d := eqFactorPart_dvd hd
      have hen : e ∣ n := dvd_trans hed hdn
      have he1 : 1 ≤ e := eqFactorPart_pos n d
      set f := n / e
      have hf1 : 1 ≤ f := Nat.div_pos (Nat.le_of_dvd hn1 hen) he1
      have hef : e * f = n := Nat.mul_div_cancel' hen
      have hmem : (e, f) ∈ S.filter (fun p ↦ p.1 * p.2 = n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨hed, by omega⟩,
            Finset.mem_Ico.mpr ⟨hf1, (Nat.div_le_self n e).trans_lt (Finset.mem_Ico.mp hn).2⟩⟩,
          hef.symm ▸ (Finset.mem_Ico.mp hn).1, hef.symm ▸ (Finset.mem_Ico.mp hn).2⟩, hef⟩
      have hsingle : (d : ℝ) * (((f : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum f 1|) ≤
          ∑ p ∈ S.filter (fun p ↦ p.1 * p.2 = n),
            (d : ℝ) * (((p.2 : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum p.2 1|) :=
        Finset.single_le_sum (f := fun p : ℕ × ℕ ↦
          (d : ℝ) * (((p.2 : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum p.2 1|))
          (fun _ _ ↦ by positivity) hmem
      have hbound := abs_sixCubesLocalSum_le_max_factor hn1 hd hdn
      dsimp only at hbound
      have he_le_d : (e : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_dvd hd hed
      have hn_cast : (n : ℝ) = (e : ℝ) * (f : ℝ) := by exact_mod_cast hef.symm
      have he_pos : (0 : ℝ) < e := by exact_mod_cast he1
      have hf_pos : (0 : ℝ) < f := by exact_mod_cast hf1
      refine le_trans ?_ hsingle
      calc ((n : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum n d|
          ≤ (((e : ℝ) * (f : ℝ)) ^ 6)⁻¹ * ((e : ℝ) ^ 7 * |sixCubesLocalSum f 1|) := by
            rw [← hn_cast]; gcongr
        _ = (e : ℝ) * (((f : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum f 1|) := by field_simp
        _ ≤ (d : ℝ) * (((f : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum f 1|) := by gcongr
    · rw [sixCubesLocalSum_eq_zero_of_not_dvd hdn, abs_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
  calc ∑ n ∈ Finset.Ico N (2 * N), ((n : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum n d|
      ≤ ∑ n ∈ Finset.Ico N (2 * N), ∑ p ∈ S.filter (fun p ↦ p.1 * p.2 = n),
          (d : ℝ) * (((p.2 : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum p.2 1|) := Finset.sum_le_sum hterm
    _ = ∑ p ∈ S, (d : ℝ) * (((p.2 : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum p.2 1|) :=
        Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ p.1 * p.2)
          (fun p hp ↦ by have h := (Finset.mem_filter.mp hp).2; exact Finset.mem_Ico.mpr ⟨h.1, h.2⟩)
          _
    _ = (d : ℝ) * ∑ p ∈ S, ((p.2 : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum p.2 1| :=
        (Finset.mul_sum _ _ _).symm

end Papers.arxiv_2304_08674

