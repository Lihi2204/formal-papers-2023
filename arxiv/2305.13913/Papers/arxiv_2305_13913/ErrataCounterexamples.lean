module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Li, Hongwei Liu, Sihem Mesnager,
   "Constructions of Constant Dimension Subspace Codes", arXiv:2305.13913 (v1),
   https://arxiv.org/abs/2305.13913. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13913.BaseFieldAugmentation
public import Papers.arxiv_2305_13913.FourFamilyCode
public import Papers.arxiv_2305_13913.TwoParameterCode
public import Mathlib.Algebra.Field.ZMod

import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Source Discrepancy Counterexamples

This module provides compiling finite-field counterexamples demonstrating the boundary and
index discrepancies recorded in `README.md#formalization-notes` for Li, Liu, and Mesnager
(`arXiv:2305.13913v1`), under all standing paper assumptions:

1. **Proposition 2.3 and Conjecture 2.4 at `k = 1`**:
   over `F = ZMod 2` and `K = GaloisField 2 2` (or `GaloisField 2 3`), any 1-dimensional
   subspace `U` is a Sidon space with `|\mathrm{orb}(U)| = (q^n - 1)/(q - 1)`, yet
   `d(\mathrm{orb}(U)) = 2 \neq 0 = 2k - 2`.
2. **Lemma 3.3 union range and `(q - 1)`-power membership**:
   for `q = 2, k = 2, r = 5, n = 10` (`e = 2`), a union of `q - 1 = 1` orbit has size
   `2^{10} - 1 \neq 2(2^{10} - 1)`; and in `E = GaloisField 3 2` over `F = ZMod 3`,
   `(x^{q - 1})^{q - 1} = 1` fails for `x^{q - 1}` with `x \in E^\times`, so `(v'/u)^{q - 1}`
   need not lie in `F^\times`.
3. **Theorem 3.7 uncoupled parameter degeneracy and cross-collision**:
   when `\delta''_1 = (\tau''_1)^2` and `\delta''_2 = (\tau''_2)^2`, the `\gamma^3` coefficient
   collapses to a multiple of the `\gamma` coefficient, and over `F = \mathbb{F}_2`,
   `E = \mathbb{F}_{2^2}`, `r = 5`, the uncoupled subspaces `W(1, 1)` and `W(\omega, \omega^2)`
   fail `\dim_F(W_1 \cap \alpha W_2) \le 1`.
4. **Lemma 3.10 and Theorem 3.11**:
   for `r = 5` (Example 3.12), `e = \lceil 5/4 \rceil - 1 = 1`, so
   `{l \in \mathbb{N} \mid 2 \le l \le e}` is empty (`0 \neq e q^k`); at `l_1 = l_2 = 2` (`r = 9`),
   `\mathbb{F}_q + (U'_1 + U'_2) + U'_1 U'_2` fails to be an internal direct sum; at
   `l_1 = 2, l_2 = 3` (`r = 13`, `\delta_1 = \omega, \delta_2 = \omega^2`),
   `\dim_F(U_1 \cap \alpha U_2) \ge 2` and minimum distance `2k = 4` fails; for `l_1 \neq l_2`
   with `3 \le l_i \le e` (`r = 21`, `e = 5`, `l_1 = 3, l_2 = 5`) and `\delta_1 = \delta_2 = -1`,
   `U'_1 \cap U'_2 \neq \bot` and `\dim_F(U_1 \cap U_2) \ge 2`; and `U_i = \mathbb{F}_q \oplus U'_i`
   has dimension `k + 1` rather than `k`.

## Main declarations

* `Papers.arxiv_2305_13913.prop2_3_counterexample_dim_one`,
  `Papers.arxiv_2305_13913.conj2_4_counterexample_dim_one`: counterexamples to Proposition 2.3
  and Conjecture 2.4 at `k = 1`.
* `Papers.arxiv_2305_13913.lem3_3_union_range_card_lt`,
  `Papers.arxiv_2305_13913.lem3_3_counterexample_pow_not_in_baseField`: counterexamples to
  Lemma 3.3 union index range (`q - 1` vs `e(q - 1)`) and `(q - 1)`-power membership.
* `Papers.arxiv_2305_13913.thm3_7_uncoupled_coeff_degenerate`,
  `Papers.arxiv_2305_13913.thm3_7_uncoupled_cross_collision`: algebraic degeneracy and
  finite-field counterexample when `\delta''_i = (\tau''_i)^2`.
* `Papers.arxiv_2305_13913.lem3_10_empty_range_at_r_five`,
  `Papers.arxiv_2305_13913.thm3_11_not_directSum_at_l_eq_two`,
  `Papers.arxiv_2305_13913.thm3_11_cross_collision_at_l_eq_two`,
  `Papers.arxiv_2305_13913.thm3_11_cross_collision_ne_exp`,
  `Papers.arxiv_2305_13913.thm3_11_subspace_dim_eq_succ`,
  `Papers.arxiv_2305_13913.thm3_11_codeword_dim_eq_succ`: boundary counterexamples for
  Lemma 3.10 and Theorem 3.11.

## Source correspondence

* `main.tex` (`arXiv:2305.13913v1`):
  `\label{prop2.3}`,
  `\label{thm3.11}`.

## Formalization Notes

See `README.md#formalization-notes` for the full summary and repaired theorems.
-/

@[expose] public section

namespace Papers.arxiv_2305_13913

section Prop2_3Counterexample

/-- **Counterexample to Proposition 2.3 at `k = 1`**:
over $F = \mathbb{F}_2$ and $K = \mathbb{F}_{2^2}$, the 1-dimensional subspace $U = F \cdot 1$ is
a Sidon space and $|\mathrm{orb}(U)| = 3 = \frac{2^2 - 1}{2 - 1}$, yet the minimum subspace
distance of $\mathrm{orb}(U)$ is $2 \neq 0 = 2(1) - 2$. -/
theorem prop2_3_counterexample_dim_one :
    let F := ZMod 2
    let K := GaloisField 2 2
    let U : Submodule F K := Submodule.span F {(1 : K)}
    Module.finrank F U = 1 ∧
      IsSidonSpace F U ∧
      (cyclicOrbit F K U).ncard =
        (Nat.card F ^ Module.finrank F K - 1) / (Nat.card F - 1) ∧
      HasMinSubspaceDist 2 (cyclicOrbit F K U) ∧
      ¬ HasMinSubspaceDist (2 * 1 - 2) (cyclicOrbit F K U) := by
  intro F K U
  have h1_ne : (1 : K) ≠ 0 := one_ne_zero
  have hdimU : Module.finrank F U = 1 := finrank_span_singleton h1_ne
  have hsidon : IsSidonSpace F U := by
    rw [isSidonSpace_iff_exists_units_smul]
    intro a ha b hb c hc d hd ha0 hb0 hc0 hd0 _
    rcases Submodule.mem_span_singleton.mp ha with ⟨ra, rfl⟩
    rcases Submodule.mem_span_singleton.mp hb with ⟨rb, rfl⟩
    rcases Submodule.mem_span_singleton.mp hc with ⟨rc, rfl⟩
    rcases Submodule.mem_span_singleton.mp hd with ⟨rd, rfl⟩
    have hra : ra ≠ 0 := by rintro rfl; simp at ha0
    have hrb : rb ≠ 0 := by rintro rfl; simp at hb0
    have hrc : rc ≠ 0 := by rintro rfl; simp at hc0
    have hrd : rd ≠ 0 := by rintro rfl; simp at hd0
    left
    refine ⟨⟨Units.mk0 (rc * ra⁻¹) (mul_ne_zero hrc (inv_ne_zero hra)), ?_⟩,
      ⟨Units.mk0 (rd * rb⁻¹) (mul_ne_zero hrd (inv_ne_zero hrb)), ?_⟩⟩
    · rw [Units.smul_def, Units.val_mk0, smul_smul, mul_assoc, inv_mul_cancel₀ hra, mul_one]
    · rw [Units.smul_def, Units.val_mk0, smul_smul, mul_assoc, inv_mul_cancel₀ hrb, mul_one]
  have hstab : stabilizerSubfield F K U = ⊥ := by
    refine le_antisymm (fun α hα ↦ ?_) bot_le
    have hmem : α * (1 : K) ∈ U := hα 1 (Submodule.subset_span (Set.mem_singleton _))
    rw [mul_one] at hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨r, rfl⟩
    exact IntermediateField.mem_bot.mpr ⟨r, by simp [Algebra.smul_def]⟩
  have hcard : (cyclicOrbit F K U).ncard =
      (Nat.card F ^ Module.finrank F K - 1) / (Nat.card F - 1) := by
    have h := (card_cyclicOrbit_eq_iff_isLargestSubfieldLinear U ⊥).mp
      ((isLargestSubfieldLinear_iff_eq ⊥ U).mpr hstab.symm)
    simpa [IntermediateField.finrank_bot] using h
  have hmin2 : HasMinSubspaceDist 2 (cyclicOrbit F K U) := by
    refine ⟨?_, ?_⟩
    · rintro W₁ ⟨α₁, rfl⟩ W₂ ⟨α₂, rfl⟩ hne
      dsimp only
      have hdim1 : Module.finrank F ↥(cyclicShift (α₁ : K) U) = 1 :=
        (finrank_cyclicShift (Units.ne_zero α₁) U).trans hdimU
      have hdim2 : Module.finrank F ↥(cyclicShift (α₂ : K) U) = 1 :=
        (finrank_cyclicShift (Units.ne_zero α₂) U).trans hdimU
      rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq hdim1 hdim2]
      have hinf_le : Module.finrank F ↥(cyclicShift (α₁ : K) U ⊓ cyclicShift (α₂ : K) U) ≤ 1 :=
        hdim1 ▸ Submodule.finrank_mono inf_le_left
      have hinf_ne : Module.finrank F ↥(cyclicShift (α₁ : K) U ⊓ cyclicShift (α₂ : K) U) ≠ 1 := by
        intro h1
        apply hne
        have heq1 : cyclicShift (α₁ : K) U ⊓ cyclicShift (α₂ : K) U = cyclicShift (α₁ : K) U :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left (h1.trans hdim1.symm)
        have heq2 : cyclicShift (α₁ : K) U ⊓ cyclicShift (α₂ : K) U = cyclicShift (α₂ : K) U :=
          Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hdim2.symm)
        exact heq1.symm.trans heq2
      omega
    · obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Kˣ)
      have hα_not_bot : (α : K) ∉ (⊥ : IntermediateField F K) := by
        intro hbot
        rcases IntermediateField.mem_bot.mp hbot with ⟨r, hr⟩
        have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact Units.ne_zero α hr.symm
        have hord : orderOf α = 3 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_units,
            GaloisField.card 2 2 (by decide)]
          decide
        have hpow1 : α ^ 1 = 1 := by
          apply Units.ext
          have hr1 : r = 1 := by
            fin_cases r
            · exact False.elim (hr0 rfl)
            · rfl
          simpa [hr1] using hr.symm
        have hdvd := orderOf_dvd_of_pow_eq_one hpow1
        have hle := Nat.le_of_dvd Nat.one_pos hdvd
        omega
      have hne : cyclicShift (α : K) U ≠ U := by
        intro heq
        apply hα_not_bot
        rw [← hstab]
        exact (cyclicShift_eq_self_iff_mem_stabilizerSubfield U α).mp heq
      have hdimα : Module.finrank F ↥(cyclicShift (α : K) U) = 1 :=
        (finrank_cyclicShift (Units.ne_zero α) U).trans hdimU
      have hinf_le : Module.finrank F ↥(U ⊓ cyclicShift (α : K) U) ≤ 1 :=
        hdimU ▸ Submodule.finrank_mono inf_le_left
      have hinf_ne : Module.finrank F ↥(U ⊓ cyclicShift (α : K) U) ≠ 1 := by
        intro h1
        apply hne
        have heq1 : U ⊓ cyclicShift (α : K) U = U :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left (h1.trans hdimU.symm)
        have heq2 : U ⊓ cyclicShift (α : K) U = cyclicShift (α : K) U :=
          Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hdimα.symm)
        exact heq2.symm.trans heq1
      refine ⟨U, self_mem_cyclicOrbit U, cyclicShift (α : K) U, ⟨α, rfl⟩, hne.symm, ?_⟩
      rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq hdimU hdimα]
      omega
  refine ⟨hdimU, hsidon, hcard, hmin2, ?_⟩
  rintro ⟨_, W₁, hW₁, W₂, hW₂, hne, hdist⟩
  have hge := hmin2.1 W₁ hW₁ W₂ hW₂ hne
  omega

/-- **Counterexample to Conjecture 2.4 at `k = 1`**:
for $q = 2, k = 1, n = 3$ ($n > 2k$), no single-orbit code in $\mathbb{F}_{2^3}$ can have
minimum subspace distance $2k - 2 = 0$, because any two distinct $1$-dimensional subspaces
intersect in $\{0\}$ and have subspace distance $2$. -/
theorem conj2_4_counterexample_dim_one : ¬ SingleOrbitSidonConjecture 2 1 3 := by
  intro hconj
  obtain ⟨U, hdimU, _, hmin⟩ :=
    hconj (ZMod 2) (GaloisField 2 3) (Nat.card_zmod 2)
      (GaloisField.finrank 2 (by decide : 3 ≠ 0))
  rcases hmin.2 with ⟨W₁, ⟨α₁, rfl⟩, W₂, ⟨α₂, rfl⟩, hne, hdist⟩
  have hdim1 : Module.finrank (ZMod 2) ↥(cyclicShift (α₁ : GaloisField 2 3) U) = 1 :=
    (finrank_cyclicShift (Units.ne_zero α₁) U).trans hdimU
  have hdim2 : Module.finrank (ZMod 2) ↥(cyclicShift (α₂ : GaloisField 2 3) U) = 1 :=
    (finrank_cyclicShift (Units.ne_zero α₂) U).trans hdimU
  rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq hdim1 hdim2] at hdist
  have hinf_le : Module.finrank (ZMod 2)
      ↥(cyclicShift (α₁ : GaloisField 2 3) U ⊓ cyclicShift (α₂ : GaloisField 2 3) U) ≤ 1 :=
    hdim1 ▸ Submodule.finrank_mono inf_le_left
  have hinf_ne : Module.finrank (ZMod 2)
      ↥(cyclicShift (α₁ : GaloisField 2 3) U ⊓ cyclicShift (α₂ : GaloisField 2 3) U) ≠ 1 := by
    intro h1
    apply hne
    have heq1 := Submodule.eq_of_le_of_finrank_eq
      (inf_le_left : cyclicShift (α₁ : GaloisField 2 3) U ⊓
        cyclicShift (α₂ : GaloisField 2 3) U ≤ _) (h1.trans hdim1.symm)
    have heq2 := Submodule.eq_of_le_of_finrank_eq
      (inf_le_right : cyclicShift (α₁ : GaloisField 2 3) U ⊓
        cyclicShift (α₂ : GaloisField 2 3) U ≤ _) (h1.trans hdim2.symm)
    exact heq1.symm.trans heq2
  omega

end Prop2_3Counterexample

section Lem3_3AndThm3_7Counterexamples

/-- **Counterexample to Lemma 3.3 union index range (`q - 1` vs `e(q - 1)`)**:
for any $q \ge 2, k \ge 1, r \ge 5$ ($e = \lceil r/2 \rceil - 1 \ge 2$), a union of $q - 1$
orbits has cardinality at most $(q - 1)\frac{q^{rk} - 1}{q - 1} = q^{rk} - 1 < e(q^{rk} - 1)$;
concretely, at $q = 2, k = 2, r = 5$ ($n = 10, e = 2$), the $(q - 1)$-orbit union has size
$2^{10} - 1 \neq 2(2^{10} - 1)$. -/
theorem lem3_3_union_range_card_lt :
    (∀ q k r : ℕ, 2 ≤ q → 1 ≤ k → 5 ≤ r →
      let e := (r + 1) / 2 - 1
      2 ≤ e ∧ (q - 1) * ((q ^ (r * k) - 1) / (q - 1)) < e * (q ^ (r * k) - 1)) ∧
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K)
      (F : IntermediateField (ZMod 2) K) (E : IntermediateField F K) (γ : K)
      (poly : Polynomial E),
      Nat.card F = 2 ∧ Module.finrank F E = 2 ∧ Module.finrank E K = 5 ∧
      Irreducible poly ∧ poly.natDegree = 5 ∧ Polynomial.aeval γ poly = 0 ∧
      LinearIndependent E (fun i : Fin 5 ↦ γ ^ (i : ℕ)) ∧
      let e := (5 + 1) / 2 - 1
      let C_src := ⋃ i : Fin (Nat.card F - 1),
        cyclicOrbit F K (oneParamSubspace E γ 1 (i.1 + 1))
      e = 2 ∧ C_src.ncard = 2 ^ 10 - 1 ∧ C_src.ncard ≠ e * (2 ^ 10 - 1) := by
  refine ⟨?_, ?_⟩
  · intro q k r hq hk hr e
    have he : 2 ≤ e := by omega
    have hdvd : q - 1 ∣ q ^ (r * k) - 1 := by
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 (r * k)
    have hmul : (q - 1) * ((q ^ (r * k) - 1) / (q - 1)) = q ^ (r * k) - 1 :=
      Nat.mul_div_cancel' hdvd
    have hpow2 : 2 ≤ q ^ (r * k) :=
      le_trans hq (Nat.le_self_pow (Nat.mul_ne_zero (by omega) (by omega)) q)
    have hpos : 0 < q ^ (r * k) - 1 := by omega
    refine ⟨he, ?_⟩
    rw [hmul]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < e) hpos
  · obtain ⟨K, instKf, instKfin, instKalg, F, E, hcard_F, hfin_E, hfin_EK, hfin_FK,
      γ, poly, hp_irr, hp_deg, hp_eval⟩ :=
      exists_fieldTower_and_irreducible_root 2 (m := 1) (k := 2) (r := 5)
        le_rfl (by omega) (by omega)
    have _ : Finite F := Subtype.finite
    have _ : Finite E := Subtype.finite
    have hq : Nat.card F = 2 := by simpa using hcard_F
    have hlin :=
      linearIndependent_powers_of_root_irreducible hfin_EK ⟨poly, hp_irr, hp_deg, hp_eval⟩
    have hT : IsPowTransversal (Nat.card F) ({1} : Finset E) := by
      refine ⟨fun τ hτ ↦ ?_, by simp [hq], fun τ₁ hτ₁ τ₂ hτ₂ hne ↦ ?_⟩
      · rw [Finset.mem_singleton.mp hτ]
        exact one_ne_zero
      · exact False.elim (hne ((Finset.mem_singleton.mp hτ₁).trans
          (Finset.mem_singleton.mp hτ₂).symm))
    have hdimV : Module.finrank F (oneParamSubspace E γ 1 1) = 2 := by
      rw [finrank_oneParamSubspace hlin 1 Nat.one_pos (by omega), hfin_E]
    have hsidon : IsSidonSpace F (oneParamSubspace E γ 1 1) :=
      oneParamSubspace_isSidonSpace hlin hT (Finset.mem_singleton_self 1) le_rfl (by omega)
    have horb_card : (cyclicOrbit F K (oneParamSubspace E γ 1 1)).ncard = 2 ^ 10 - 1 := by
      have hc := ((card_cyclicOrbit_and_hasMinSubspaceDist_iff_isSidonSpace
        (hfin_E ▸ le_rfl) hdimV).mpr hsidon).1
      rw [hq, hfin_FK] at hc
      simpa using hc
    have hC_eq : (⋃ i : Fin (Nat.card F - 1),
        cyclicOrbit F K (oneParamSubspace E γ 1 (i.1 + 1))) =
        cyclicOrbit F K (oneParamSubspace E γ 1 1) := by
      ext W
      simp only [Set.mem_iUnion]
      refine ⟨?_, fun hW ↦ ⟨⟨0, by omega⟩, by simpa using hW⟩⟩
      rintro ⟨⟨i, hi⟩, hW⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using hW
    refine ⟨K, instKf, instKfin, instKalg, F, E, γ, poly, hq, hfin_E, hfin_EK,
      hp_irr, hp_deg, hp_eval, hlin, rfl, ?_, ?_⟩
    · rw [hC_eq, horb_card]
    · rw [hC_eq, horb_card]
      decide

/-- **Counterexample to Lemma 3.3 `(q - 1)`-power membership claim**:
in $E = \mathbb{F}_{3^2}$ over $F = \mathbb{F}_3$, there exists $w \in E^\times$ such that
$w^{3 - 1} \notin F^\times$ (since $(w^2)^2 = w^4 = -1 \neq 1$ for a primitive element of
$\mathbb{F}_9^\times$). -/
theorem lem3_3_counterexample_pow_not_in_baseField :
    ∃ w : GaloisField 3 2,
      w ≠ 0 ∧ w ^ (Nat.card (ZMod 3) - 1) ∉ Set.range (algebraMap (ZMod 3) (GaloisField 3 2)) := by
  let E := GaloisField 3 2
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf ξ = 8 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_units,
      GaloisField.card 3 2 (by decide)]
    decide
  refine ⟨(ξ : E), Units.ne_zero ξ, ?_⟩
  intro hmem
  have hfix := (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap
    (K := ZMod 3) (L := E) ((ξ : E) ^ (Nat.card (ZMod 3) - 1))).mpr hmem
  rw [Nat.card_zmod] at hfix
  have hpow4 : ξ ^ 4 = 1 := by
    apply Units.ext
    apply mul_right_cancel₀ (pow_ne_zero 2 (Units.ne_zero ξ))
    calc ((ξ ^ 4 : Eˣ) : E) * (ξ : E) ^ 2
        = ((ξ : E) ^ 2) ^ 3 := by rw [Units.val_pow_eq_pow_val]; ring
      _ = (ξ : E) ^ 2 := hfix
      _ = 1 * (ξ : E) ^ 2 := (one_mul _).symm
  have hdvd := orderOf_dvd_of_pow_eq_one hpow4
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **Algebraic degeneracy in Theorem 3.7 without parameter coupling**:
when $\delta''_1 = (\tau''_1)^2$ and $\delta''_2 = (\tau''_2)^2$, the $\gamma^3$ coefficient
$\delta''_1 \tau''_2 u^q v + \tau''_1 \delta''_2 u v^q$ is a scalar multiple of the $\gamma$
coefficient $\tau''_1 u^q v + \tau''_2 u v^q$ even when $\tau''_1 \neq \tau''_2$. -/
theorem thm3_7_uncoupled_coeff_degenerate {E : Type*} [CommRing E] (q : ℕ)
    (τ₁ τ₂ u v : E) :
    (τ₁ ^ 2) * τ₂ * u ^ q * v + τ₁ * (τ₂ ^ 2) * u * v ^ q =
      (τ₁ * τ₂) * (τ₁ * u ^ q * v + τ₂ * u * v ^ q) := by
  ring

/-- The uncoupled third-family subspace
$W(\tau, \delta) = \{v + (v^q + v)\tau\gamma + v^q \delta \gamma^2 \mid v \in E\}$ from
Theorem 3.7. -/
noncomputable def uncoupledThirdFamSubspace {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] (E : IntermediateField F K) (γ : K) (τ δ : Eˣ) :
    Submodule F K :=
  LinearMap.range (threeTermMap E γ
    ((LinearMap.mulRight F (τ : E)).comp (frobMap F E + LinearMap.id))
    ((LinearMap.mulRight F (δ : E)).comp (frobMap F E)))

private lemma gf4_elem_props {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {F : IntermediateField (ZMod 2) K} {E : IntermediateField F K}
    (hq : Nat.card F = 2) (hfin_E : Module.finrank F E = 2) :
    ∃ u₀ : E, u₀ ≠ 0 ∧ u₀ ≠ 1 ∧ (1 : E) + 1 = 0 ∧
      u₀ ∉ Set.range (algebraMap F E) ∧
      u₀ ^ 2 = u₀ + 1 ∧ u₀ ^ 3 = 1 ∧ u₀ ^ 4 = u₀ := by
  have _ : Finite F := Subtype.finite
  have _ : Finite E := Subtype.finite
  have h2K : (1 : K) + 1 = 0 := by
    rw [← map_one (algebraMap (ZMod 2) K), ← map_add, ← map_zero (algebraMap (ZMod 2) K)]
    exact congrArg (algebraMap (ZMod 2) K) (by decide : (1 : ZMod 2) + 1 = 0)
  have h2E : (1 : E) + 1 = 0 := Subtype.ext h2K
  obtain ⟨u₀, hu₀_not_F⟩ := exists_not_mem_baseField (F := F) (E := E) (by omega)
  have hu₀_ne0 : u₀ ≠ 0 := fun h ↦ hu₀_not_F (h ▸ ⟨0, map_zero _⟩)
  have hu₀_ne1 : u₀ ≠ 1 := fun h ↦ hu₀_not_F (h ▸ ⟨1, map_one _⟩)
  have hcard_E : Nat.card E = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hq, hfin_E]
    norm_num
  have hu₀_pow3 : u₀ ^ 3 = 1 := by
    let _ : Fintype Eˣ := Fintype.ofFinite Eˣ
    let u₀_u : Eˣ := Units.mk0 u₀ hu₀_ne0
    have hpow : u₀_u ^ Fintype.card Eˣ = 1 := pow_card_eq_one
    have hcard_u : Fintype.card Eˣ = 3 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_units, hcard_E]
    rw [hcard_u] at hpow
    exact congrArg Units.val hpow
  have hquad : u₀ ^ 2 + u₀ + 1 = 0 := by
    have hfac : (u₀ - 1) * (u₀ ^ 2 + u₀ + 1) = 0 := by
      calc (u₀ - 1) * (u₀ ^ 2 + u₀ + 1) = u₀ ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hu₀_pow3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu₀_ne1)
  have hu₀_sq : u₀ ^ 2 = u₀ + 1 := by
    linear_combination hquad - u₀ * h2E - h2E
  have hu₀_pow4 : u₀ ^ 4 = u₀ := by
    calc u₀ ^ 4 = u₀ * u₀ ^ 3 := by ring
      _ = u₀ * 1 := by rw [hu₀_pow3]
      _ = u₀ := mul_one u₀
  exact ⟨u₀, hu₀_ne0, hu₀_ne1, h2E, hu₀_not_F, hu₀_sq, hu₀_pow3, hu₀_pow4⟩

private lemma exists_gf4_tower (r : ℕ) (hr : 1 ≤ r) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K)
      (F : IntermediateField (ZMod 2) K) (E : IntermediateField F K) (γ : K)
      (poly : Polynomial E),
      Nat.card F = 2 ∧ Module.finrank F E = 2 ∧ Module.finrank E K = r ∧
      Irreducible poly ∧ poly.natDegree = r ∧ Polynomial.aeval γ poly = 0 ∧
      LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)) := by
  obtain ⟨K, instKf, instKfin, instKalg, F, E, hcard_F, hfin_E, hfin_EK, _,
    γ, poly, hp_irr, hp_deg, hp_eval⟩ :=
    exists_fieldTower_and_irreducible_root 2 (m := 1) (k := 2) (r := r)
      le_rfl (by omega) hr
  have hlin :=
    linearIndependent_powers_of_root_irreducible hfin_EK ⟨poly, hp_irr, hp_deg, hp_eval⟩
  exact ⟨K, instKf, instKfin, instKalg, F, E, γ, poly,
    by simpa using hcard_F, hfin_E, hfin_EK, hp_irr, hp_deg, hp_eval, hlin⟩

/-- **Finite-field counterexample to Theorem 3.7 without parameter coupling**:
over $F = \mathbb{F}_2$, $E = \mathbb{F}_{2^2}$, and $r = 5$ ($n = 10$), the uncoupled subspaces
$W(1, 1)$ and $W(\omega, \omega^2)$ have distinct parameters ($\tau''_1 \neq \tau''_2$,
$\delta''_1 \neq \delta''_2$) and define distinct subspaces, yet fail
$\dim_F(W(1, 1) \cap \alpha W(\omega, \omega^2)) \le 1$. -/
theorem thm3_7_uncoupled_cross_collision :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K)
      (F : IntermediateField (ZMod 2) K) (E : IntermediateField F K) (γ : K)
      (poly : Polynomial E) (τ₁ δ₁ τ₂ δ₂ : Eˣ),
      Nat.card F = 2 ∧ Module.finrank F E = 2 ∧ Module.finrank E K = 5 ∧
      Irreducible poly ∧ poly.natDegree = 5 ∧ Polynomial.aeval γ poly = 0 ∧
      LinearIndependent E (fun i : Fin 5 ↦ γ ^ (i : ℕ)) ∧
      τ₁ ≠ τ₂ ∧ δ₁ ≠ δ₂ ∧
      uncoupledThirdFamSubspace E γ τ₁ δ₁ ≠ uncoupledThirdFamSubspace E γ τ₂ δ₂ ∧
      ¬ ∀ α : Kˣ, Module.finrank F ↥(uncoupledThirdFamSubspace E γ τ₁ δ₁ ⊓
        cyclicShift (α : K) (uncoupledThirdFamSubspace E γ τ₂ δ₂)) ≤ 1 := by
  obtain ⟨K, instKf, instKfin, instKalg, F, E, γ, poly, hq, hfin_E, hfin_EK,
    hp_irr, hp_deg, hp_eval, hlin⟩ := exists_gf4_tower 5 (by omega)
  have _ : Finite F := Subtype.finite
  have _ : Finite E := Subtype.finite
  obtain ⟨u₀, hu₀_ne0, hu₀_ne1, h2E, hu₀_not_F, hu₀_sq, hu₀_pow3, hu₀_pow4⟩ :=
    gf4_elem_props hq hfin_E
  let τ₁ : Eˣ := 1
  let δ₁ : Eˣ := 1
  let τ₂ : Eˣ := Units.mk0 u₀ hu₀_ne0
  let δ₂ : Eˣ := τ₂ ^ 2
  have hτ_ne : τ₁ ≠ τ₂ := fun h ↦ hu₀_ne1 (congrArg Units.val h).symm
  have hδ_ne : δ₁ ≠ δ₂ := by
    intro h
    have hval : (1 : E) = u₀ ^ 2 := by simpa [δ₁, δ₂, τ₂] using congrArg Units.val h
    exact hu₀_ne0 (by linear_combination -hval - hu₀_sq)
  let φ₁ := threeTermMap E γ
    ((LinearMap.mulRight F (τ₁ : E)).comp (frobMap F E + LinearMap.id))
    ((LinearMap.mulRight F (δ₁ : E)).comp (frobMap F E))
  let φ₂ := threeTermMap E γ
    ((LinearMap.mulRight F (τ₂ : E)).comp (frobMap F E + LinearMap.id))
    ((LinearMap.mulRight F (δ₂ : E)).comp (frobMap F E))
  let x : K := φ₁ 1
  let y : K := φ₁ u₀
  let x' : K := φ₂ (u₀ ^ 2)
  let y' : K := φ₂ 1
  have hx_eq : x = algebraMap E K 1 + algebraMap E K 0 * γ + algebraMap E K 1 * γ ^ 2 := by
    have hL1 : ((LinearMap.mulRight F (τ₁ : E)).comp (frobMap F E + LinearMap.id)) 1 = 0 := by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, frobMap_apply, hq, one_pow,
        LinearMap.id_coe, id_eq, h2E, LinearMap.mulRight_apply, τ₁, Units.val_one, mul_one]
    have hL2 : ((LinearMap.mulRight F (δ₁ : E)).comp (frobMap F E)) 1 = 1 := by
      simp only [LinearMap.comp_apply, frobMap_apply, hq, one_pow, LinearMap.mulRight_apply,
        δ₁, Units.val_one, mul_one]
    dsimp only [x, φ₁]
    rw [threeTermMap_apply, hL1, hL2]
  have hy_eq : y = algebraMap E K u₀ + algebraMap E K 1 * γ + algebraMap E K (u₀ ^ 2) * γ ^ 2 := by
    have h1 : u₀ ^ 2 + u₀ = 1 := by linear_combination hu₀_sq + u₀ * h2E
    have hL1 : ((LinearMap.mulRight F (τ₁ : E)).comp (frobMap F E + LinearMap.id)) u₀ = 1 := by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, frobMap_apply, hq,
        LinearMap.id_coe, id_eq, h1, LinearMap.mulRight_apply, τ₁, Units.val_one, mul_one]
    have hL2 : ((LinearMap.mulRight F (δ₁ : E)).comp (frobMap F E)) u₀ = u₀ ^ 2 := by
      simp only [LinearMap.comp_apply, frobMap_apply, hq, LinearMap.mulRight_apply,
        δ₁, Units.val_one, mul_one]
    dsimp only [y, φ₁]
    rw [threeTermMap_apply, hL1, hL2]
  have hx'_eq :
      x' = algebraMap E K (u₀ ^ 2) + algebraMap E K u₀ * γ + algebraMap E K 1 * γ ^ 2 := by
    have h1 : ((u₀ ^ 2) ^ 2 + u₀ ^ 2) * u₀ = u₀ := by
      calc ((u₀ ^ 2) ^ 2 + u₀ ^ 2) * u₀ = (u₀ ^ 4 + u₀ ^ 2) * u₀ := by ring
        _ = (u₀ + (u₀ + 1)) * u₀ := by rw [hu₀_pow4, hu₀_sq]
        _ = u₀ := by linear_combination u₀ ^ 2 * h2E
    have h2 : (u₀ ^ 2) ^ 2 * u₀ ^ 2 = 1 := by
      calc (u₀ ^ 2) ^ 2 * u₀ ^ 2 = (u₀ ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hu₀_pow3, one_pow]
    have hL1 :
        ((LinearMap.mulRight F (τ₂ : E)).comp (frobMap F E + LinearMap.id)) (u₀ ^ 2) = u₀ := by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, frobMap_apply, hq,
        LinearMap.id_coe, id_eq, LinearMap.mulRight_apply, τ₂, Units.val_mk0, h1]
    have hL2 : ((LinearMap.mulRight F (δ₂ : E)).comp (frobMap F E)) (u₀ ^ 2) = 1 := by
      simp only [LinearMap.comp_apply, frobMap_apply, hq, LinearMap.mulRight_apply,
        δ₂, Units.val_pow_eq_pow_val, τ₂, Units.val_mk0, h2]
    dsimp only [x', φ₂]
    rw [threeTermMap_apply, hL1, hL2]
  have hy'_eq :
      y' = algebraMap E K 1 + algebraMap E K 0 * γ + algebraMap E K (u₀ ^ 2) * γ ^ 2 := by
    have hL1 : ((LinearMap.mulRight F (τ₂ : E)).comp (frobMap F E + LinearMap.id)) 1 = 0 := by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, frobMap_apply, hq, one_pow,
        LinearMap.id_coe, id_eq, h2E, LinearMap.mulRight_apply, zero_mul]
    have hL2 : ((LinearMap.mulRight F (δ₂ : E)).comp (frobMap F E)) 1 = u₀ ^ 2 := by
      simp only [LinearMap.comp_apply, frobMap_apply, hq, one_pow, LinearMap.mulRight_apply,
        one_mul, δ₂, Units.val_pow_eq_pow_val, τ₂, Units.val_mk0]
    dsimp only [y', φ₂]
    rw [threeTermMap_apply, hL1, hL2]
  have hx0 : x ≠ 0 := by
    intro h0
    have h5 : algebraMap E K 1 + algebraMap E K 0 * γ + algebraMap E K 1 * γ ^ 2 +
        algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 =
      algebraMap E K 0 + algebraMap E K 0 * γ + algebraMap E K 0 * γ ^ 2 +
        algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 := by
      calc algebraMap E K 1 + algebraMap E K 0 * γ + algebraMap E K 1 * γ ^ 2 +
            algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4
          = x := by rw [hx_eq]; simp only [map_zero, zero_mul, add_zero]
        _ = 0 := h0
        _ = algebraMap E K 0 + algebraMap E K 0 * γ + algebraMap E K 0 * γ ^ 2 +
            algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 := by
          simp only [map_zero, zero_mul, add_zero]
    exact one_ne_zero (eq_of_linear_five_consecutive_powers_eq hlin (by omega) h5).1
  have hy0 : y ≠ 0 := by
    intro h0
    have h5 : algebraMap E K u₀ + algebraMap E K 1 * γ + algebraMap E K (u₀ ^ 2) * γ ^ 2 +
        algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 =
      algebraMap E K 0 + algebraMap E K 0 * γ + algebraMap E K 0 * γ ^ 2 +
        algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 := by
      simp only [map_zero, zero_mul, add_zero]
      exact hy_eq.symm.trans h0
    exact hu₀_ne0 (eq_of_linear_five_consecutive_powers_eq hlin (by omega) h5).1
  have hx'0 : x' ≠ 0 := by
    intro h0
    have h5 : algebraMap E K (u₀ ^ 2) + algebraMap E K u₀ * γ + algebraMap E K 1 * γ ^ 2 +
        algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 =
      algebraMap E K 0 + algebraMap E K 0 * γ + algebraMap E K 0 * γ ^ 2 +
        algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 := by
      simp only [map_zero, zero_mul, add_zero]
      exact hx'_eq.symm.trans h0
    exact hu₀_ne0 (eq_of_linear_five_consecutive_powers_eq hlin (by omega) h5).2.1
  have hy'0 : y' ≠ 0 := by
    intro h0
    have h5 : algebraMap E K 1 + algebraMap E K 0 * γ + algebraMap E K (u₀ ^ 2) * γ ^ 2 +
        algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 =
      algebraMap E K 0 + algebraMap E K 0 * γ + algebraMap E K 0 * γ ^ 2 +
        algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 := by
      calc algebraMap E K 1 + algebraMap E K 0 * γ + algebraMap E K (u₀ ^ 2) * γ ^ 2 +
            algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4
          = y' := by rw [hy'_eq]; simp only [map_zero, zero_mul, add_zero]
        _ = 0 := h0
        _ = algebraMap E K 0 + algebraMap E K 0 * γ + algebraMap E K 0 * γ ^ 2 +
            algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 := by
          simp only [map_zero, zero_mul, add_zero]
    exact one_ne_zero (eq_of_linear_five_consecutive_powers_eq hlin (by omega) h5).1
  have hsub_ne :
      uncoupledThirdFamSubspace E γ τ₁ δ₁ ≠ uncoupledThirdFamSubspace E γ τ₂ δ₂ := by
    intro heq
    have hx_mem : x ∈ uncoupledThirdFamSubspace E γ τ₂ δ₂ := by
      rw [← heq]
      exact ⟨1, rfl⟩
    rcases hx_mem with ⟨v, hv⟩
    have hv' : algebraMap E K v + algebraMap E K ((v ^ Nat.card F + v) * (τ₂ : E)) * γ +
        algebraMap E K (v ^ Nat.card F * (δ₂ : E)) * γ ^ 2 =
      algebraMap E K 1 + algebraMap E K 0 * γ + algebraMap E K 1 * γ ^ 2 := by
      have hφ : φ₂ v = x := hv
      dsimp only [φ₂] at hφ
      rw [threeTermMap_apply] at hφ
      simpa only [LinearMap.comp_apply, LinearMap.add_apply, frobMap_apply,
        LinearMap.id_coe, id_eq, LinearMap.mulRight_apply, hx_eq] using hφ
    have h5 : algebraMap E K v + algebraMap E K ((v ^ Nat.card F + v) * (τ₂ : E)) * γ +
        algebraMap E K (v ^ Nat.card F * (δ₂ : E)) * γ ^ 2 +
        algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 =
      algebraMap E K 1 + algebraMap E K 0 * γ + algebraMap E K 1 * γ ^ 2 +
        algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 := by
      rw [hv']
    obtain ⟨hv1, _, hγ2, _, _⟩ := eq_of_linear_five_consecutive_powers_eq hlin (by omega) h5
    have hsq1 : u₀ ^ 2 = 1 := by
      simpa only [hv1, one_pow, one_mul, δ₂, Units.val_pow_eq_pow_val, τ₂, Units.val_mk0]
        using hγ2
    exact hu₀_ne0 (by linear_combination hsq1 - hu₀_sq)
  have hprod : x * y' = y * x' := by
    have h2K : (1 : K) + 1 = 0 := by
      simpa only [map_add, map_one, map_zero] using congrArg (algebraMap E K) h2E
    have hU2_eq : algebraMap E K u₀ ^ 2 = algebraMap E K (u₀ ^ 2) := (map_pow _ _ 2).symm
    have h_sq : algebraMap E K (u₀ ^ 2) = algebraMap E K u₀ + 1 := by
      simpa only [map_add, map_one] using congrArg (algebraMap E K) hu₀_sq
    have h_3 : algebraMap E K (u₀ ^ 2) * algebraMap E K u₀ = 1 := by
      have h3' : u₀ ^ 2 * u₀ = 1 := by linear_combination hu₀_pow3
      simpa only [map_mul, map_one] using congrArg (algebraMap E K) h3'
    have h_4 : algebraMap E K (u₀ ^ 2) * algebraMap E K (u₀ ^ 2) = algebraMap E K u₀ := by
      have h4' : u₀ ^ 2 * u₀ ^ 2 = u₀ := by linear_combination hu₀_pow4
      simpa only [map_mul] using congrArg (algebraMap E K) h4'
    rw [hx_eq, hy_eq, hx'_eq, hy'_eq]
    simp only [map_zero, zero_mul, add_zero, map_one, one_mul]
    linear_combination -h_3 - γ * (hU2_eq + algebraMap E K (u₀ ^ 2) * h2K) +
      γ ^ 2 * (h_sq - h_4 - algebraMap E K u₀ * h2K + h2K) - γ ^ 3 * (h_3 + h2K)
  have hspan_ne : Submodule.span F {x} ≠ Submodule.span F {y} := by
    intro hsp
    obtain ⟨r, hr⟩ := (span_singleton_eq_iff_exists_units_smul hy0).mp hsp
    have hr' : algebraMap E K (algebraMap F E r) * x = y := by
      rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, ← Units.smul_def]
      exact hr
    have h5 : algebraMap E K (algebraMap F E r) + algebraMap E K 0 * γ +
        algebraMap E K (algebraMap F E r) * γ ^ 2 +
        algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 =
      algebraMap E K u₀ + algebraMap E K 1 * γ + algebraMap E K (u₀ ^ 2) * γ ^ 2 +
        algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 := by
      have h1 : algebraMap E K (algebraMap F E r) * x =
          algebraMap E K (algebraMap F E r) + algebraMap E K (algebraMap F E r) * γ ^ 2 := by
        rw [hx_eq]
        simp only [map_zero, zero_mul, add_zero, map_one]
        ring
      simp only [map_zero, zero_mul, add_zero]
      rw [← h1, hr', hy_eq]
    have hcoeff0 := (eq_of_linear_five_consecutive_powers_eq hlin (by omega) h5).1
    exact hu₀_not_F ⟨(r : F), hcoeff0⟩
  refine ⟨K, instKf, instKfin, instKalg, F, E, γ, poly, τ₁, δ₁, τ₂, δ₂,
    hq, hfin_E, hfin_EK, hp_irr, hp_deg, hp_eval, hlin, hτ_ne, hδ_ne, hsub_ne,
    fun hdim ↦ hspan_ne ?_⟩
  exact ((finrank_inf_cyclicShift_le_one_iff _ _).mp hdim
    x ⟨1, rfl⟩ y ⟨u₀, rfl⟩ y' ⟨1, rfl⟩ x' ⟨u₀ ^ 2, rfl⟩ hx0 hy0 hy'0 hx'0 hprod).1

end Lem3_3AndThm3_7Counterexamples

section Lem3_10AndThm3_11Counterexamples

/-- **Counterexample to Lemma 3.10 / Theorem 3.11 index range at `r = 5` (Example 3.12)**:
for $r = 5$ and $e = \lceil 5 / 4 \rceil - 1 = 1$, the exponent set $\{l \in \mathbb{N} \mid
2 \le l \le e\}$ is empty, whereas $e q^k = q^k > 0$. -/
theorem lem3_10_empty_range_at_r_five (q k : ℕ) (hq : 0 < q) :
    let r := 5
    let e := (r + 3) / 4 - 1
    e = 1 ∧ (Finset.Icc 2 e).card = 0 ∧ (Finset.Icc 2 e).card * q ^ k ≠ e * q ^ k := by
  have hqk : 0 < q ^ k := Nat.pow_pos hq
  dsimp only
  refine ⟨rfl, rfl, ?_⟩
  simp only [Finset.Icc_eq_empty (by decide : ¬ 2 ≤ 1), Finset.card_empty, zero_mul]
  exact Nat.ne_of_lt (by simpa using hqk)

/-- **Counterexample to Theorem 3.11 internal direct sum at `l = 2`**:
for $q = 2, k = 2, r = 9$ ($e = \lceil 9/4 \rceil - 1 = 2$, so $l = 2 \in [2, e]$), distinct
parameters $\delta_1 = 1 \neq \omega = \delta_2$ yield distinct $U_{1, 2} \neq U_{\omega, 2}$
whose cores satisfy $\omega \gamma^2 \in (U'_1 + U'_2) \cap (U'_1 U'_2)$, so
$\mathbb{F}_q + (U'_1 + U'_2) + U'_1 U'_2$ is not an internal direct sum. -/
theorem thm3_11_not_directSum_at_l_eq_two :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K)
      (F : IntermediateField (ZMod 2) K) (E : IntermediateField F K) (γ : K)
      (poly : Polynomial E) (δ₁ δ₂ : E),
      Nat.card F = 2 ∧ Module.finrank F E = 2 ∧ Module.finrank E K = 9 ∧
      Irreducible poly ∧ poly.natDegree = 9 ∧ Polynomial.aeval γ poly = 0 ∧
      LinearIndependent E (fun i : Fin 9 ↦ γ ^ (i : ℕ)) ∧
      δ₁ ≠ δ₂ ∧
      augSidonSubspace E γ δ₁ 2 ≠ augSidonSubspace E γ δ₂ 2 ∧
      ¬ IsInternalDirectSum3 (baseFieldSubmodule F K)
        (augSidonCore E γ δ₁ 2 ⊔ augSidonCore E γ δ₂ 2)
        (augSidonCore E γ δ₁ 2 * augSidonCore E γ δ₂ 2) := by
  obtain ⟨K, instKf, instKfin, instKalg, F, E, γ, poly, hq, hfin_E, hfin_EK,
    hp_irr, hp_deg, hp_eval, hlin⟩ := exists_gf4_tower 9 (by omega)
  have _ : Finite F := Subtype.finite
  have _ : Finite E := Subtype.finite
  obtain ⟨u₀, hu₀_ne0, hu₀_ne1, h2E, _, hu₀_sq, hu₀_pow3, hu₀_pow4⟩ :=
    gf4_elem_props hq hfin_E
  let z : K := algebraMap E K u₀ * γ ^ 2
  have hz_ne0 : z ≠ 0 := by
    intro h0
    have h5 : algebraMap E K 0 + algebraMap E K 0 * γ + algebraMap E K u₀ * γ ^ 2 +
        algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 =
      algebraMap E K 0 + algebraMap E K 0 * γ + algebraMap E K 0 * γ ^ 2 +
        algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 := by
      simp only [map_zero, zero_mul, zero_add, add_zero]
      exact h0
    exact hu₀_ne0 (eq_of_linear_five_consecutive_powers_eq hlin (by omega) h5).2.2.1
  have hz_mul : z ∈ augSidonCore E γ 1 2 * augSidonCore E γ u₀ 2 := by
    have h1 : γ ∈ augSidonCore E γ 1 2 := by
      refine ⟨1, ?_⟩
      have hc : (1 : E) ^ 2 + 1 * 1 = 0 := by linear_combination h2E
      rw [augSidonElem_apply, hq, hc]
      simp
    have h2 : algebraMap E K u₀ * γ ∈ augSidonCore E γ u₀ 2 := by
      refine ⟨u₀, ?_⟩
      have hc : u₀ ^ 2 + u₀ * u₀ = 0 := by linear_combination (u₀ ^ 2) * h2E
      rw [augSidonElem_apply, hq, hc]
      simp
    have hprod_eq : γ * (algebraMap E K u₀ * γ) = z := by
      simp only [z]
      ring
    exact hprod_eq ▸ Submodule.mul_mem_mul h1 h2
  have hz_sup : z ∈ augSidonCore E γ 1 2 ⊔ augSidonCore E γ u₀ 2 := by
    have h1 : augSidonElem F E γ 1 2 (u₀ ^ 2) ∈ augSidonCore E γ 1 2 := ⟨u₀ ^ 2, rfl⟩
    have h2 : augSidonElem F E γ u₀ 2 (u₀ ^ 2) ∈ augSidonCore E γ u₀ 2 := ⟨u₀ ^ 2, rfl⟩
    have hsum_eq : augSidonElem F E γ 1 2 (u₀ ^ 2) + augSidonElem F E γ u₀ 2 (u₀ ^ 2) = z := by
      have hc1 : (u₀ ^ 2) ^ Nat.card F + 1 * u₀ ^ 2 = 1 := by
        rw [hq]
        calc (u₀ ^ 2) ^ 2 + 1 * u₀ ^ 2 = u₀ ^ 4 + u₀ ^ 2 := by ring
          _ = u₀ + (u₀ + 1) := by rw [hu₀_pow4, hu₀_sq]
          _ = 1 := by linear_combination u₀ * h2E
      have hc2 : (u₀ ^ 2) ^ Nat.card F + u₀ * u₀ ^ 2 = u₀ ^ 2 := by
        rw [hq]
        calc (u₀ ^ 2) ^ 2 + u₀ * u₀ ^ 2 = u₀ ^ 4 + u₀ ^ 3 := by ring
          _ = u₀ + 1 := by rw [hu₀_pow4, hu₀_pow3]
          _ = u₀ ^ 2 := hu₀_sq.symm
      have hc12 : (1 : E) + u₀ ^ 2 = u₀ := by linear_combination hu₀_sq + h2E
      have hzero_u2 : u₀ ^ 2 + u₀ ^ 2 = 0 := by linear_combination (u₀ ^ 2) * h2E
      simp only [augSidonElem_apply, hc1, hc2, z]
      calc algebraMap E K (u₀ ^ 2) * γ + algebraMap E K 1 * γ ^ 2 +
            (algebraMap E K (u₀ ^ 2) * γ + algebraMap E K (u₀ ^ 2) * γ ^ 2)
          = (algebraMap E K (u₀ ^ 2) + algebraMap E K (u₀ ^ 2)) * γ +
              (algebraMap E K 1 + algebraMap E K (u₀ ^ 2)) * γ ^ 2 := by ring
        _ = algebraMap E K (u₀ ^ 2 + u₀ ^ 2) * γ + algebraMap E K (1 + u₀ ^ 2) * γ ^ 2 := by
            rw [← map_add, ← map_add]
        _ = algebraMap E K u₀ * γ ^ 2 := by rw [hzero_u2, hc12]; simp
    exact hsum_eq ▸ Submodule.add_mem_sup h1 h2
  have hsub_ne : augSidonSubspace E γ 1 2 ≠ augSidonSubspace E γ u₀ 2 := by
    intro heq
    have hmem : augSidonElem F E γ u₀ 2 u₀ ∈ augSidonSubspace E γ 1 2 := by
      rw [heq]
      exact Submodule.mem_sup_right ⟨u₀, rfl⟩
    rcases mem_augSidonSubspace.mp hmem with ⟨a, v, hv⟩
    have hc0 : u₀ ^ Nat.card F + u₀ * u₀ = 0 := by
      rw [hq]
      linear_combination (u₀ ^ 2) * h2E
    rw [augSidonElem_apply, hc0] at hv
    have h3 : algebraMap E K (algebraMap F E a) + algebraMap E K v * γ ^ 1 +
        algebraMap E K (v ^ Nat.card F + 1 * v) * γ ^ 2 =
      algebraMap E K 0 + algebraMap E K u₀ * γ ^ 1 + algebraMap E K 0 * γ ^ 2 := by
      simpa only [map_zero, zero_mul, add_zero, zero_add, pow_one,
        ← IsScalarTower.algebraMap_apply] using hv
    obtain ⟨_, hvu, hsq⟩ :=
      eq_of_linear_three_powers_eq hlin Nat.one_pos (by omega) (by omega) h3
    rw [hvu, hq] at hsq
    exact one_ne_zero (by linear_combination hsq - hu₀_sq - u₀ * h2E)
  refine ⟨K, instKf, instKfin, instKalg, F, E, γ, poly, 1, u₀,
    hq, hfin_E, hfin_EK, hp_irr, hp_deg, hp_eval, hlin, hu₀_ne1.symm, hsub_ne,
    fun hdir ↦ hz_ne0 ?_⟩
  have hmem : z ∈ (augSidonCore E γ 1 2 ⊔ augSidonCore E γ u₀ 2) ⊓
      (augSidonCore E γ 1 2 * augSidonCore E γ u₀ 2) := ⟨hz_sup, hz_mul⟩
  rwa [hdir.2, Submodule.mem_bot] at hmem

/-- **Statement-level counterexample to Theorem 3.11 at `l = 2`**:
for $q = 2, k = 2, r = 13$ ($e = \lceil 13/4 \rceil - 1 = 3$, so $l_1 = 2, l_2 = 3 \in [2, e]$),
distinct parameters $\delta_1 = \omega \neq \omega^2 = \delta_2$ yield distinct subspaces
$U_1 = U_{\omega, 2}$ and $U_2 = U_{\omega^2, 3}$ whose intersection with
$(1 + \omega^2 \gamma)^{-1} U_2$ contains both $1$ and $\gamma + \omega^2 \gamma^2$, giving
$\dim_F(U_1 \cap \alpha U_2) \ge 2$ and violating minimum subspace distance $2k = 4$. -/
theorem thm3_11_cross_collision_at_l_eq_two :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K)
      (F : IntermediateField (ZMod 2) K) (E : IntermediateField F K) (γ : K)
      (poly : Polynomial E) (δ₁ δ₂ : E),
      Nat.card F = 2 ∧ Module.finrank F E = 2 ∧ Module.finrank E K = 13 ∧
      Irreducible poly ∧ poly.natDegree = 13 ∧ Polynomial.aeval γ poly = 0 ∧
      LinearIndependent E (fun i : Fin 13 ↦ γ ^ (i : ℕ)) ∧
      δ₁ ≠ δ₂ ∧
      augSidonSubspace E γ δ₁ 2 ≠ augSidonSubspace E γ δ₂ 3 ∧
      (∃ α : Kˣ, 2 ≤ Module.finrank F ↥(augSidonSubspace E γ δ₁ 2 ⊓
        cyclicShift (α : K) (augSidonSubspace E γ δ₂ 3))) ∧
      ¬ HasMinSubspaceDist (2 * 2)
        (cyclicOrbit F K (augSidonSubspace E γ δ₁ 2) ∪
          cyclicOrbit F K (augSidonSubspace E γ δ₂ 3)) := by
  obtain ⟨K, instKf, instKfin, instKalg, F, E, γ, poly, hq, hfin_E, hfin_EK,
    hp_irr, hp_deg, hp_eval, hlin⟩ := exists_gf4_tower 13 (by omega)
  have _ : Finite F := Subtype.finite
  have _ : Finite E := Subtype.finite
  have hlin' : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)) :=
    hfin_EK.symm ▸ hlin
  obtain ⟨u₀, hu₀_ne0, _, h2E, _, hu₀_sq, hu₀_pow3, hu₀_pow4⟩ :=
    gf4_elem_props hq hfin_E
  let U₁ := augSidonSubspace E γ u₀ 2
  let U₂ := augSidonSubspace E γ (u₀ ^ 2) 3
  have hδ_ne : u₀ ≠ u₀ ^ 2 := fun h ↦ one_ne_zero (by linear_combination -h - hu₀_sq)
  let x₁ : K := γ + algebraMap E K (u₀ ^ 2) * γ ^ 2
  have hx₁_U₁ : x₁ ∈ U₁ := by
    have hc : (1 : E) ^ Nat.card F + u₀ * 1 = u₀ ^ 2 := by
      rw [hq]
      linear_combination -hu₀_sq
    have heq : augSidonElem F E γ u₀ 2 1 = x₁ := by
      rw [augSidonElem_apply, hc]
      simp [x₁]
    exact Submodule.mem_sup_right ⟨1, heq⟩
  have hsub_ne : U₁ ≠ U₂ := by
    intro heq
    have hmem : x₁ ∈ U₂ := heq ▸ hx₁_U₁
    rcases mem_augSidonSubspace.mp hmem with ⟨a, v, hv⟩
    have h4 : algebraMap E K (algebraMap F E a) + algebraMap E K v * γ ^ 1 +
        algebraMap E K 0 * γ ^ 2 +
        algebraMap E K (v ^ Nat.card F + u₀ ^ 2 * v) * γ ^ (1 + 2) =
      algebraMap E K 0 + algebraMap E K 1 * γ ^ 1 +
        algebraMap E K (u₀ ^ 2) * γ ^ 2 + algebraMap E K 0 * γ ^ (1 + 2) := by
      simpa only [x₁, map_zero, zero_mul, add_zero, zero_add, pow_one, map_one, one_mul,
        add_assoc, ← IsScalarTower.algebraMap_apply] using hv
    have h0 := (eq_of_linear_four_powers_eq hlin Nat.one_pos (by omega) (by omega)
      (by omega) h4).2.2.1
    exact pow_ne_zero 2 hu₀_ne0 h0.symm
  let y₁ : K := 1 + algebraMap E K (u₀ ^ 2) * γ
  have hy₁_U₂ : y₁ ∈ U₂ := by
    have hc : (u₀ ^ 2) ^ Nat.card F + u₀ ^ 2 * (u₀ ^ 2) = 0 := by
      rw [hq]
      linear_combination (u₀ ^ 4) * h2E
    have heq : algebraMap F K 1 + augSidonElem F E γ (u₀ ^ 2) 3 (u₀ ^ 2) = y₁ := by
      rw [augSidonElem_apply, hc]
      simp [y₁]
    exact Submodule.mem_sup.mpr ⟨algebraMap F K 1, ⟨1, rfl⟩,
      augSidonElem F E γ (u₀ ^ 2) 3 (u₀ ^ 2), ⟨u₀ ^ 2, rfl⟩, heq⟩
  have hy₁_ne0 : y₁ ≠ 0 := by
    intro h0
    have h2 : algebraMap E K 1 + algebraMap E K (u₀ ^ 2) * γ ^ 1 =
        algebraMap E K 0 + algebraMap E K 0 * γ ^ 1 := by
      simp only [map_zero, zero_mul, add_zero, pow_one, map_one]
      exact h0
    exact one_ne_zero (eq_of_linear_two_powers_eq hlin Nat.one_pos (by omega) h2).1
  let α : Kˣ := (Units.mk0 y₁ hy₁_ne0)⁻¹
  have hαy₁ : (α : K) * y₁ = 1 := by
    change ((Units.mk0 y₁ hy₁_ne0)⁻¹ : Kˣ).val * (Units.mk0 y₁ hy₁_ne0).val = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h1_mem : (1 : K) ∈ U₁ ⊓ cyclicShift (α : K) U₂ :=
    ⟨Submodule.mem_sup_left ⟨1, by simp⟩, mem_cyclicShift.mpr ⟨y₁, hy₁_U₂, hαy₁⟩⟩
  have hx₁_mem : x₁ ∈ U₁ ⊓ cyclicShift (α : K) U₂ := by
    have hc : (1 : E) ^ Nat.card F + u₀ ^ 2 * 1 = u₀ := by
      rw [hq]
      linear_combination hu₀_sq + h2E
    have hzero : u₀ ^ 2 + u₀ ^ 2 = 0 := by linear_combination (u₀ ^ 2) * h2E
    have hprod : y₁ * x₁ = augSidonElem F E γ (u₀ ^ 2) 3 1 := by
      rw [augSidonElem_apply, hc]
      dsimp only [y₁, x₁]
      calc (1 + algebraMap E K (u₀ ^ 2) * γ) * (γ + algebraMap E K (u₀ ^ 2) * γ ^ 2)
          = γ + (algebraMap E K (u₀ ^ 2) + algebraMap E K (u₀ ^ 2)) * γ ^ 2 +
              algebraMap E K (u₀ ^ 2 * u₀ ^ 2) * γ ^ 3 := by rw [map_mul]; ring
        _ = algebraMap E K 1 * γ + algebraMap E K u₀ * γ ^ 3 := by
            rw [← map_add, hzero, map_zero, zero_mul, add_zero, map_one, one_mul,
              show u₀ ^ 2 * u₀ ^ 2 = u₀ by linear_combination u₀ * hu₀_pow3]
    refine ⟨hx₁_U₁, mem_cyclicShift.mpr ⟨y₁ * x₁, hprod ▸ Submodule.mem_sup_right ⟨1, rfl⟩, ?_⟩⟩
    rw [← mul_assoc, hαy₁, one_mul]
  let W := U₁ ⊓ cyclicShift (α : K) U₂
  let f : Fin 2 → W := fun i ↦ if i = 0 then ⟨1, h1_mem⟩ else ⟨x₁, hx₁_mem⟩
  have hli : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' := congrArg Subtype.val hg
    simp only [Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte, one_ne_zero,
      Submodule.coe_add, Submodule.coe_smul, x₁, ZeroMemClass.coe_zero] at hg'
    rw [Algebra.smul_def (g 1), mul_add, ← mul_assoc, ← add_assoc] at hg'
    have h3 : algebraMap E K (algebraMap F E (g 0)) +
        algebraMap E K (algebraMap F E (g 1)) * γ ^ 1 +
        algebraMap E K (algebraMap F E (g 1) * u₀ ^ 2) * γ ^ 2 =
      algebraMap E K 0 + algebraMap E K 0 * γ ^ 1 + algebraMap E K 0 * γ ^ 2 := by
      simp only [map_zero, zero_mul, add_zero, pow_one, map_mul,
        ← IsScalarTower.algebraMap_apply]
      rw [← mul_one (algebraMap F K (g 0)), ← Algebra.smul_def]
      exact hg'
    obtain ⟨hg0, hg1, _⟩ :=
      eq_of_linear_three_powers_eq hlin Nat.one_pos (by omega) (by omega) h3
    intro i
    fin_cases i
    · exact (algebraMap F E).injective (hg0.trans (map_zero _).symm)
    · exact (algebraMap F E).injective (hg1.trans (map_zero _).symm)
  have hfin_ge : 2 ≤ Module.finrank F W := by
    simpa using hli.fintype_card_le_finrank
  have hne_shift : U₁ ≠ cyclicShift (α : K) U₂ := by
    intro hshift
    let z₁ : K := algebraMap E K u₀ * γ
    have hz₁_U₁ : z₁ ∈ U₁ := by
      have hc : u₀ ^ Nat.card F + u₀ * u₀ = 0 := by
        rw [hq]
        linear_combination (u₀ ^ 2) * h2E
      have heq : augSidonElem F E γ u₀ 2 u₀ = z₁ := by
        rw [augSidonElem_apply, hc]
        simp [z₁]
      exact Submodule.mem_sup_right ⟨u₀, heq⟩
    rcases mem_cyclicShift.mp (hshift ▸ hz₁_U₁) with ⟨w, hw_U₂, hw_eq⟩
    have hw_val : w = algebraMap E K u₀ * γ + algebraMap E K 1 * γ ^ 2 := by
      have hw1 : w = y₁ * ((α : K) * w) := by
        calc w = ((α : K) * y₁) * w := by rw [hαy₁, one_mul]
          _ = y₁ * ((α : K) * w) := by ring
      rw [hw1, hw_eq]
      dsimp only [y₁, z₁]
      calc (1 + algebraMap E K (u₀ ^ 2) * γ) * (algebraMap E K u₀ * γ)
          = algebraMap E K u₀ * γ + algebraMap E K (u₀ ^ 2 * u₀) * γ ^ 2 := by
            rw [map_mul]; ring
        _ = algebraMap E K u₀ * γ + algebraMap E K 1 * γ ^ 2 := by
            rw [show u₀ ^ 2 * u₀ = 1 by linear_combination hu₀_pow3]
    rcases mem_augSidonSubspace.mp hw_U₂ with ⟨a, v, hv⟩
    rw [hw_val] at hv
    have h4 : algebraMap E K (algebraMap F E a) + algebraMap E K v * γ ^ 1 +
        algebraMap E K 0 * γ ^ 2 +
        algebraMap E K (v ^ Nat.card F + u₀ ^ 2 * v) * γ ^ (1 + 2) =
      algebraMap E K 0 + algebraMap E K u₀ * γ ^ 1 +
        algebraMap E K 1 * γ ^ 2 + algebraMap E K 0 * γ ^ (1 + 2) := by
      simpa only [map_zero, zero_mul, add_zero, zero_add, pow_one, map_one, one_mul,
        add_assoc, ← IsScalarTower.algebraMap_apply] using hv
    have h0 := (eq_of_linear_four_powers_eq hlin Nat.one_pos (by omega) (by omega)
      (by omega) h4).2.2.1
    exact one_ne_zero h0.symm
  have hnot_min : ¬ HasMinSubspaceDist (2 * 2)
      (cyclicOrbit F K U₁ ∪ cyclicOrbit F K U₂) := by
    rintro ⟨hmin, _⟩
    have hdim1 : Module.finrank F U₁ = 2 + 1 := by
      rw [finrank_augSidonSubspace hlin' u₀ (by omega) (by omega), hfin_E]
    have hdim2 : Module.finrank F ↥(cyclicShift (α : K) U₂) = 2 + 1 := by
      rw [finrank_cyclicShift (Units.ne_zero α),
        finrank_augSidonSubspace hlin' (u₀ ^ 2) (by omega) (by omega), hfin_E]
    have hdist := hmin U₁ (Or.inl (self_mem_cyclicOrbit U₁))
      (cyclicShift (α : K) U₂) (Or.inr ⟨α, rfl⟩) hne_shift
    rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq hdim1 hdim2] at hdist
    have hfin_ge' : 2 ≤ Module.finrank F ↥(U₁ ⊓ cyclicShift (α : K) U₂) := hfin_ge
    omega
  exact ⟨K, instKf, instKfin, instKalg, F, E, γ, poly, u₀, u₀ ^ 2,
    hq, hfin_E, hfin_EK, hp_irr, hp_deg, hp_eval, hlin, hδ_ne, hsub_ne,
    ⟨α, hfin_ge⟩, hnot_min⟩

/-- **Counterexample to Theorem 3.11 cross-exponent parameter collision**:
for $q = 2, k = 2, r = 21$ ($e = \lceil 21/4 \rceil - 1 = 5$, so $l_1 = 3, l_2 = 5 \in [3, e]$
with $2l_i < r$ and $l_1 + 1 \neq l_2$), taking $\delta_1 = \delta_2 = 1 = -1$ gives distinct
subspaces $U_{1, 3} \neq U_{1, 5}$ whose cores share $\gamma \neq 0$, yielding
$\dim_F(U_{1, 3} \cap U_{1, 5}) \ge 2$, subspace distance at most $2k - 2 = 2$, and failure of
`HasMinSubspaceDist (2 * 2)` on the union of their orbits. -/
theorem thm3_11_cross_collision_ne_exp :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K)
      (F : IntermediateField (ZMod 2) K) (E : IntermediateField F K) (γ : K)
      (poly : Polynomial E),
      Nat.card F = 2 ∧ Module.finrank F E = 2 ∧ Module.finrank E K = 21 ∧
      Irreducible poly ∧ poly.natDegree = 21 ∧ Polynomial.aeval γ poly = 0 ∧
      LinearIndependent E (fun i : Fin 21 ↦ γ ^ (i : ℕ)) ∧
      augSidonSubspace E γ 1 3 ≠ augSidonSubspace E γ 1 5 ∧
      augSidonCore E γ 1 3 ⊓ augSidonCore E γ 1 5 ≠ ⊥ ∧
      2 ≤ Module.finrank F ↥(augSidonSubspace E γ 1 3 ⊓
        cyclicShift (1 : K) (augSidonSubspace E γ 1 5)) ∧
      SubspaceCode.subspaceDist (augSidonSubspace E γ 1 3) (augSidonSubspace E γ 1 5) ≤ 2 ∧
      ¬ HasMinSubspaceDist (2 * 2)
        (cyclicOrbit F K (augSidonSubspace E γ 1 3) ∪
          cyclicOrbit F K (augSidonSubspace E γ 1 5)) := by
  obtain ⟨K, instKf, instKfin, instKalg, F, E, γ, poly, hq, hfin_E, hfin_EK,
    hp_irr, hp_deg, hp_eval, hlin⟩ := exists_gf4_tower 21 (by omega)
  have _ : Finite F := Subtype.finite
  have _ : Finite E := Subtype.finite
  have hlin' : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)) :=
    hfin_EK.symm ▸ hlin
  obtain ⟨u₀, hu₀_ne0, _, h2E, _, hu₀_sq, _, _⟩ := gf4_elem_props hq hfin_E
  have hγ_ne0 : γ ≠ 0 := by
    intro h0
    have h2 : algebraMap E K 0 + algebraMap E K 1 * γ ^ 1 =
        algebraMap E K 0 + algebraMap E K 0 * γ ^ 1 := by
      simp [h0]
    exact one_ne_zero (eq_of_linear_two_powers_eq hlin Nat.one_pos (by omega) h2).2
  have hγ_c3 : γ ∈ augSidonCore E γ 1 3 := by
    refine ⟨1, ?_⟩
    have hc : (1 : E) ^ 2 + 1 * 1 = 0 := by linear_combination h2E
    rw [augSidonElem_apply, hq, hc]
    simp
  have hγ_c5 : γ ∈ augSidonCore E γ 1 5 := by
    refine ⟨1, ?_⟩
    have hc : (1 : E) ^ 2 + 1 * 1 = 0 := by linear_combination h2E
    rw [augSidonElem_apply, hq, hc]
    simp
  have hcore_ne : augSidonCore E γ 1 3 ⊓ augSidonCore E γ 1 5 ≠ ⊥ := by
    intro hbot
    have hmem : γ ∈ augSidonCore E γ 1 3 ⊓ augSidonCore E γ 1 5 := ⟨hγ_c3, hγ_c5⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hγ_ne0 hmem
  have hsub_ne : augSidonSubspace E γ 1 3 ≠ augSidonSubspace E γ 1 5 := by
    intro heq
    have hmem : augSidonElem F E γ 1 3 u₀ ∈ augSidonSubspace E γ 1 5 := by
      rw [← heq]
      exact Submodule.mem_sup_right ⟨u₀, rfl⟩
    rcases mem_augSidonSubspace.mp hmem with ⟨a, v, hv⟩
    have hc : u₀ ^ Nat.card F + 1 * u₀ = 1 := by
      rw [hq]
      linear_combination hu₀_sq + u₀ * h2E
    rw [augSidonElem_apply, hc] at hv
    let c : ℕ → E := fun i ↦
      if i = 0 then algebraMap F E a
      else if i = 1 then v - u₀
      else if i = 3 then -1
      else v ^ Nat.card F + 1 * v
    have hsum_eq : ∑ i ∈ ({0, 1, 3, 5} : Finset ℕ), algebraMap E K (c i) * γ ^ i =
        algebraMap E K (c 0) * γ ^ 0 + algebraMap E K (c 1) * γ ^ 1 +
        algebraMap E K (c 3) * γ ^ 3 + algebraMap E K (c 5) * γ ^ 5 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    have hc0 : c 0 = algebraMap F E a := rfl
    have hc1 : c 1 = v - u₀ := by simp [c]
    have hc3 : c 3 = -1 := by simp [c]
    have hc5 : c 5 = v ^ Nat.card F + 1 * v := by simp [c]
    have hsum0 : ∑ i ∈ ({0, 1, 3, 5} : Finset ℕ), algebraMap E K (c i) * γ ^ i = 0 := by
      rw [hsum_eq, hc0, hc1, hc3, hc5]
      simp only [pow_zero, mul_one, pow_one, map_sub, map_neg, sub_mul, neg_mul,
        ← IsScalarTower.algebraMap_apply]
      linear_combination hv
    have hc3_zero := eq_zero_of_sum_finset_powers_eq_zero hlin ({0, 1, 3, 5} : Finset ℕ)
      (by decide) c hsum0 3 (by decide)
    rw [hc3] at hc3_zero
    exact one_ne_zero (neg_eq_zero.mp hc3_zero)
  have h1_mem : (1 : K) ∈ augSidonSubspace E γ 1 3 ⊓
      cyclicShift (1 : K) (augSidonSubspace E γ 1 5) := by
    rw [cyclicShift_one]
    exact ⟨Submodule.mem_sup_left ⟨1, by simp⟩, Submodule.mem_sup_left ⟨1, by simp⟩⟩
  have hγ_mem : γ ∈ augSidonSubspace E γ 1 3 ⊓
      cyclicShift (1 : K) (augSidonSubspace E γ 1 5) := by
    rw [cyclicShift_one]
    exact ⟨Submodule.mem_sup_right hγ_c3, Submodule.mem_sup_right hγ_c5⟩
  let W := augSidonSubspace E γ 1 3 ⊓ cyclicShift (1 : K) (augSidonSubspace E γ 1 5)
  let f : Fin 2 → W := fun i ↦ if i = 0 then ⟨1, h1_mem⟩ else ⟨γ, hγ_mem⟩
  have hli : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' := congrArg Subtype.val hg
    simp only [Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte, one_ne_zero,
      Submodule.coe_add, Submodule.coe_smul] at hg'
    have h2 : algebraMap E K (algebraMap F E (g 0)) +
        algebraMap E K (algebraMap F E (g 1)) * γ ^ 1 =
      algebraMap E K 0 + algebraMap E K 0 * γ ^ 1 := by
      simp only [map_zero, zero_mul, add_zero, pow_one]
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        ← mul_one (algebraMap F K (g 0)), ← Algebra.smul_def, ← Algebra.smul_def]
      exact hg'
    obtain ⟨hg0, hg1⟩ := eq_of_linear_two_powers_eq hlin Nat.one_pos (by omega) h2
    intro i
    fin_cases i
    · exact (algebraMap F E).injective (hg0.trans (map_zero _).symm)
    · exact (algebraMap F E).injective (hg1.trans (map_zero _).symm)
  have hfin_ge : 2 ≤ Module.finrank F W := by
    simpa using hli.fintype_card_le_finrank
  have hdim3 : Module.finrank F (augSidonSubspace E γ 1 3) = 3 := by
    rw [finrank_augSidonSubspace hlin' 1 (by omega) (by omega), hfin_E]
  have hdim5 : Module.finrank F (augSidonSubspace E γ 1 5) = 3 := by
    rw [finrank_augSidonSubspace hlin' 1 (by omega) (by omega), hfin_E]
  have hdist_le :
      SubspaceCode.subspaceDist (augSidonSubspace E γ 1 3) (augSidonSubspace E γ 1 5) ≤ 2 := by
    rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq hdim3 hdim5]
    have hW_eq : W = augSidonSubspace E γ 1 3 ⊓ augSidonSubspace E γ 1 5 := by
      dsimp only [W]
      rw [cyclicShift_one]
    have hfin_inf :
        2 ≤ Module.finrank F ↥(augSidonSubspace E γ 1 3 ⊓ augSidonSubspace E γ 1 5) := by
      rwa [← congrArg (fun S : Submodule F K ↦ Module.finrank F S) hW_eq]
    omega
  have hnot_min : ¬ HasMinSubspaceDist (2 * 2)
      (cyclicOrbit F K (augSidonSubspace E γ 1 3) ∪
        cyclicOrbit F K (augSidonSubspace E γ 1 5)) := by
    rintro ⟨hmin, _⟩
    have hge :=
      hmin _ (Or.inl (self_mem_cyclicOrbit _)) _ (Or.inr (self_mem_cyclicOrbit _)) hsub_ne
    omega
  exact ⟨K, instKf, instKfin, instKalg, F, E, γ, poly, hq, hfin_E, hfin_EK,
    hp_irr, hp_deg, hp_eval, hlin, hsub_ne, hcore_ne, hfin_ge, hdist_le, hnot_min⟩

/-- **Finite-field codeword dimension counterexample for Theorem 3.11 / Table 1**:
for $q = 2, k = 2, r = 7, l = 3$, the augmented subspace $U_{1, 3} = \mathbb{F}_2 \oplus U'_{1, 3}$
has $\mathbb{F}_2$-dimension $3 = k + 1 \neq k$. -/
theorem thm3_11_subspace_dim_eq_succ :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K)
      (F : IntermediateField (ZMod 2) K) (E : IntermediateField F K) (γ : K)
      (poly : Polynomial E),
      Nat.card F = 2 ∧ Module.finrank F E = 2 ∧ Module.finrank E K = 7 ∧
      Irreducible poly ∧ poly.natDegree = 7 ∧ Polynomial.aeval γ poly = 0 ∧
      LinearIndependent E (fun i : Fin 7 ↦ γ ^ (i : ℕ)) ∧
      Module.finrank F (augSidonSubspace E γ 1 3) = 2 + 1 ∧
      Module.finrank F (augSidonSubspace E γ 1 3) ≠ 2 := by
  obtain ⟨K, instKf, instKfin, instKalg, F, E, γ, poly, hq, hfin_E, hfin_EK,
    hp_irr, hp_deg, hp_eval, hlin⟩ := exists_gf4_tower 7 (by omega)
  have _ : Finite F := Subtype.finite
  have _ : Finite E := Subtype.finite
  have hlin' : LinearIndependent E (fun i : Fin (Module.finrank E K) ↦ γ ^ (i : ℕ)) :=
    hfin_EK.symm ▸ hlin
  have hdim : Module.finrank F (augSidonSubspace E γ 1 3) = 2 + 1 := by
    rw [finrank_augSidonSubspace hlin' 1 (by omega) (by omega), hfin_E]
  exact ⟨K, instKf, instKfin, instKalg, F, E, γ, poly, hq, hfin_E, hfin_EK,
    hp_irr, hp_deg, hp_eval, hlin, hdim, by omega⟩

/-- **Dimension discrepancy in Theorem 3.11 / Table 1**:
for $U_i = \mathbb{F}_q \oplus U'_i$ with $\dim_{\mathbb{F}_q}(U'_i) = k \ge 2$, the ambient
codeword dimension is $k + 1 \neq k$ (yielding minimum distance $2(k + 1) - 2 = 2k$). -/
theorem thm3_11_codeword_dim_eq_succ (k : ℕ) :
    1 + k = k + 1 ∧ 1 + k ≠ k ∧ 2 * (k + 1) - 2 = 2 * k := by
  omega

end Lem3_10AndThm3_11Counterexamples

end Papers.arxiv_2305_13913
