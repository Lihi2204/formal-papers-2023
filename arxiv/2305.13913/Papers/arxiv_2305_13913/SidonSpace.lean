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

public import Papers.arxiv_2305_13913.CyclicOrbit
public import Mathlib.Algebra.Algebra.Operations

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sidon Spaces and Single-Orbit Subspace Codes

This module formalizes Section 2 of
Li, Liu, and Mesnager (`arXiv:2305.13913v1`), building on `CyclicOrbit`:

1. **Sidon spaces and single-orbit codes**:
   `IsSidonSpace F U` and the equivalence for `2 ≤ k = \dim_F U` between `U` being a Sidon space
   and `\mathrm{orb}(U)` having size `(q^n - 1) / (q - 1)` and minimum subspace distance `2k - 2`.
2. **Cross-orbit intersection criterion**:
   the product characterization of `\dim_F(U \cap \alpha V) \le 1` for all `\alpha \in K^\times`
   and its multi-orbit union consequence.

## Main declarations

* `Papers.arxiv_2305_13913.IsSidonSpace`,
  `Papers.arxiv_2305_13913.card_cyclicOrbit_and_hasMinSubspaceDist_iff_isSidonSpace`:
  Sidon space definition and Proposition 2.3.
* `Papers.arxiv_2305_13913.finrank_inf_cyclicShift_le_one_iff`,
  `Papers.arxiv_2305_13913.multiOrbitCode_card_and_isMinDistCode`,
  `Papers.arxiv_2305_13913.multiOrbitCode_hasMinSubspaceDist`:
  Proposition 2.5 and multi-orbit code assembly.

## Source correspondence

* `main.tex` (`arXiv:2305.13913v1`):
  * `\label{def2.2}`: `IsSidonSpace`, `isSidonSpace_def`, `isSidonSpace_iff_exists_units_smul`.
  * `\label{prop2.3}`: `card_cyclicOrbit_and_hasMinSubspaceDist_iff_isSidonSpace`.
  * `\label{prop2.5}`: `finrank_inf_cyclicShift_le_one_iff`.

## Formalization Notes

* In `\label{prop2.3}`, the equivalence requires `2 \le k`: for `k = 1` and `n \ge 2`, any
  `1`-dimensional subspace `U` is a Sidon space with `|\mathrm{orb}(U)| = (q^n - 1)/(q - 1)`, but
  distinct lines meet trivially so `d(\mathrm{orb}(U)) = 2 \neq 0 = 2k - 2`.
-/

@[expose] public section

namespace Papers.arxiv_2305_13913

section SidonSpaces

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

variable (F) in
/-- **Definition 2.2**: an $F$-subspace $U \le K$ is a *Sidon space* if for any
nonzero $a, b, c, d \in U$ with $ab = cd$, $\{aF, bF\} = \{cF, dF\}$. -/
def IsSidonSpace (U : Submodule F K) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a * b = c * d →
      ({Submodule.span F {a}, Submodule.span F {b}} : Set (Submodule F K)) =
        {Submodule.span F {c}, Submodule.span F {d}}

/-- Definitional unfolding of `IsSidonSpace`. -/
lemma isSidonSpace_def (U : Submodule F K) :
    IsSidonSpace F U ↔
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
        a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a * b = c * d →
          ({Submodule.span F {a}, Submodule.span F {b}} : Set (Submodule F K)) =
            {Submodule.span F {c}, Submodule.span F {d}} := Iff.rfl

/-- Two nonzero elements of $K$ span the same $F$-line iff they differ by a unit in $F^\times$. -/
lemma span_singleton_eq_iff_exists_units_smul {x y : K} (hy : y ≠ 0) :
    Submodule.span F {x} = Submodule.span F {y} ↔ ∃ r : Fˣ, r • x = y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hy_mem : y ∈ Submodule.span F {x} := h ▸ Submodule.subset_span (Set.mem_singleton y)
    rcases Submodule.mem_span_singleton.mp hy_mem with ⟨r, rfl⟩
    have hr : r ≠ 0 := by
      rintro rfl
      simp at hy
    exact ⟨Units.mk0 r hr, rfl⟩
  · rintro ⟨r, rfl⟩
    ext z
    simp only [Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s * (r⁻¹ : Fˣ), by
        rw [Units.smul_def, mul_smul, ← Units.smul_def, ← Units.smul_def]
        congr 1
        exact inv_smul_smul r x⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s * (r : F), by rw [mul_smul, Units.smul_def]⟩

/-- Scalar-multiple characterization of `IsSidonSpace`. -/
theorem isSidonSpace_iff_exists_units_smul (U : Submodule F K) :
    IsSidonSpace F U ↔
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
        a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a * b = c * d →
          ((∃ r : Fˣ, r • a = c) ∧ (∃ s : Fˣ, s • b = d)) ∨
          ((∃ r : Fˣ, r • a = d) ∧ (∃ s : Fˣ, s • b = c)) := by
  refine ⟨fun hU a ha b hb c hc d hd ha0 hb0 hc0 hd0 hab ↦ ?_,
    fun hU a ha b hb c hc d hd ha0 hb0 hc0 hd0 hab ↦ ?_⟩
  · have hset := hU a ha b hb c hc d hd ha0 hb0 hc0 hd0 hab
    have hmem : Submodule.span F {a} ∈
        ({Submodule.span F {c}, Submodule.span F {d}} : Set (Submodule F K)) := by
      rw [← hset]; simp
    rcases hmem with hac | had
    · left
      obtain ⟨r, hr⟩ := (span_singleton_eq_iff_exists_units_smul hc0).mp hac
      refine ⟨⟨r, hr⟩, ⟨r⁻¹, ?_⟩⟩
      have hab' : algebraMap F K r * (a * b) = algebraMap F K r * (c * d) :=
        congrArg (algebraMap F K r * ·) hab
      have hca : algebraMap F K r * a = c := by rwa [Units.smul_def, Algebra.smul_def] at hr
      have hbd : b = algebraMap F K r * d := by
        apply mul_left_cancel₀ hc0
        calc c * b = (algebraMap F K r * a) * b := by rw [hca]
          _ = algebraMap F K r * (a * b) := mul_assoc _ _ _
          _ = algebraMap F K r * (c * d) := hab'
          _ = c * (algebraMap F K r * d) := mul_left_comm _ _ _
      rw [Units.smul_def, Algebra.smul_def, hbd, ← mul_assoc, ← map_mul,
        Units.inv_mul, map_one, one_mul]
    · right
      obtain ⟨r, hr⟩ := (span_singleton_eq_iff_exists_units_smul hd0).mp had
      refine ⟨⟨r, hr⟩, ⟨r⁻¹, ?_⟩⟩
      have hab' : algebraMap F K r * (a * b) = algebraMap F K r * (c * d) :=
        congrArg (algebraMap F K r * ·) hab
      have hda : algebraMap F K r * a = d := by rwa [Units.smul_def, Algebra.smul_def] at hr
      have hbc : b = algebraMap F K r * c := by
        apply mul_left_cancel₀ hd0
        calc d * b = (algebraMap F K r * a) * b := by rw [hda]
          _ = algebraMap F K r * (a * b) := mul_assoc _ _ _
          _ = algebraMap F K r * (c * d) := hab'
          _ = d * (algebraMap F K r * c) := by ring
      rw [Units.smul_def, Algebra.smul_def, hbc, ← mul_assoc, ← map_mul,
        Units.inv_mul, map_one, one_mul]
  · rcases hU a ha b hb c hc d hd ha0 hb0 hc0 hd0 hab with ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ | ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    · rw [(span_singleton_eq_iff_exists_units_smul hc0).mpr ⟨r, hr⟩,
        (span_singleton_eq_iff_exists_units_smul hd0).mpr ⟨s, hs⟩]
    · rw [(span_singleton_eq_iff_exists_units_smul hd0).mpr ⟨r, hr⟩,
        (span_singleton_eq_iff_exists_units_smul hc0).mpr ⟨s, hs⟩, Set.pair_comm]

/-- **Proposition 2.5**: for any two $F$-subspaces $U, V \le K$,
$\dim_F(U \cap \alpha V) \le 1$ for all $\alpha \in K^\times$ if and only if for all nonzero
$a, c \in U$ and $b, d \in V$, $ab = cd$ implies $aF = cF$ and $bF = dF$. -/
theorem finrank_inf_cyclicShift_le_one_iff [Finite K] (U V : Submodule F K) :
    (∀ α : Kˣ, Module.finrank F ↥(U ⊓ cyclicShift (α : K) V) ≤ 1) ↔
      ∀ a ∈ U, ∀ c ∈ U, ∀ b ∈ V, ∀ d ∈ V,
        a ≠ 0 → c ≠ 0 → b ≠ 0 → d ≠ 0 → a * b = c * d →
          Submodule.span F {a} = Submodule.span F {c} ∧
            Submodule.span F {b} = Submodule.span F {d} := by
  refine ⟨fun hdim a ha c hc b hb d hd ha0 hc0 hb0 hd0 hab ↦ ?_,
    fun hprod α ↦ ?_⟩
  · let α : Kˣ := Units.mk0 (a * d⁻¹) (mul_ne_zero ha0 (inv_ne_zero hd0))
    have ha_mem : a ∈ U ⊓ cyclicShift (α : K) V := by
      refine ⟨ha, mem_cyclicShift.mpr ⟨d, hd, ?_⟩⟩
      simp [α, mul_assoc, inv_mul_cancel₀ hd0]
    have hc_mem : c ∈ U ⊓ cyclicShift (α : K) V := by
      refine ⟨hc, mem_cyclicShift.mpr ⟨b, hb, ?_⟩⟩
      have had_cb : a * d⁻¹ = c * b⁻¹ := by
        rw [mul_inv_eq_iff_eq_mul₀ hd0]
        calc a = (a * b) * b⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb0, mul_one]
          _ = (c * d) * b⁻¹ := by rw [hab]
          _ = c * b⁻¹ * d := mul_right_comm c d b⁻¹
      simp [α, had_cb, mul_assoc, inv_mul_cancel₀ hb0]
    have hle := hdim α
    have hspan_eq : Submodule.span F {a} = U ⊓ cyclicShift (α : K) V := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem)) ?_
      rw [finrank_span_singleton ha0]
      have hpos : 0 < Module.finrank F ↥(U ⊓ cyclicShift (α : K) V) :=
        Module.finrank_pos_iff.mpr ⟨⟨⟨a, ha_mem⟩, 0, fun h ↦ ha0 (congrArg Subtype.val h)⟩⟩
      omega
    have hc_span : c ∈ Submodule.span F {a} := hspan_eq ▸ hc_mem
    rcases Submodule.mem_span_singleton.mp hc_span with ⟨r, rfl⟩
    have hr0 : r ≠ 0 := by rintro rfl; simp at hc0
    have hac : Submodule.span F {a} = Submodule.span F {r • a} :=
      (span_singleton_eq_iff_exists_units_smul hc0).mpr ⟨Units.mk0 r hr0, rfl⟩
    have hbd_eq : b = r • d := by
      apply mul_left_cancel₀ ha0
      calc a * b = (r • a) * d := hab
        _ = r • (a * d) := smul_mul_assoc r a d
        _ = a * (r • d) := (mul_smul_comm r a d).symm
    refine ⟨hac, ?_⟩
    rw [hbd_eq]
    exact ((span_singleton_eq_iff_exists_units_smul (hbd_eq ▸ hb0)).mpr
      ⟨Units.mk0 r hr0, rfl⟩).symm
  · rw [finrank_le_one_iff]
    by_cases hbot : U ⊓ cyclicShift (α : K) V = ⊥
    · refine ⟨0, fun w ↦ ⟨0, Subtype.ext ?_⟩⟩
      have hw0 : (w : K) = 0 := (Submodule.mem_bot F).mp (hbot ▸ w.2)
      simp [hw0]
    · obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      refine ⟨⟨w₀, hw₀_mem⟩, fun w ↦ ?_⟩
      rcases eq_or_ne (w : K) 0 with hw0 | hw_ne
      · exact ⟨0, Subtype.ext (by simp [hw0])⟩
      · rcases hw₀_mem with ⟨hw₀U, hw₀_sh⟩
        rcases mem_cyclicShift.mp hw₀_sh with ⟨d, hdV, hd_eq⟩
        rcases w.2 with ⟨hwU, hw_sh⟩
        rcases mem_cyclicShift.mp hw_sh with ⟨b, hbV, hb_eq⟩
        have hd0 : d ≠ 0 := by rintro rfl; simp [← hd_eq] at hw₀_ne
        have hb0 : b ≠ 0 := by rintro rfl; simp [← hb_eq] at hw_ne
        have hmul : w₀ * b = (w : K) * d := by
          calc w₀ * b = ((α : K) * d) * b := by rw [hd_eq]
            _ = ((α : K) * b) * d := mul_right_comm _ _ _
            _ = (w : K) * d := by rw [hb_eq]
        obtain ⟨hspan, _⟩ := hprod w₀ hw₀U (w : K) hwU b hbV d hdV hw₀_ne hw_ne hb0 hd0 hmul
        obtain ⟨r, hr⟩ := (span_singleton_eq_iff_exists_units_smul hw_ne).mp hspan
        exact ⟨(r : F), Subtype.ext hr⟩

/-- **Proposition 2.3**: for an $F$-subspace $U \le K$ of dimension $k \ge 2$,
$\mathrm{orb}(U)$ has cardinality $\frac{q^n - 1}{q - 1}$ and minimum subspace distance $2k - 2$
if and only if $U$ is a Sidon space. -/
theorem card_cyclicOrbit_and_hasMinSubspaceDist_iff_isSidonSpace [Finite F] [Finite K]
    {k : ℕ} (hk : 2 ≤ k) {U : Submodule F K} (hU : Module.finrank F U = k) :
    ((cyclicOrbit F K U).ncard =
        (Nat.card F ^ Module.finrank F K - 1) / (Nat.card F - 1) ∧
      HasMinSubspaceDist (2 * k - 2) (cyclicOrbit F K U)) ↔
      IsSidonSpace F U := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite F
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hfin_bot : Module.finrank F (⊥ : IntermediateField F K) = 1 :=
    IntermediateField.finrank_bot
  refine ⟨?_, ?_⟩
  · rintro ⟨hcard, hmin, _⟩
    have hlargest : IsLargestSubfieldLinear (⊥ : IntermediateField F K) U := by
      rw [card_cyclicOrbit_eq_iff_isLargestSubfieldLinear U ⊥, hfin_bot, pow_one]
      exact hcard
    have hstab_eq : stabilizerSubfield F K U = ⊥ :=
      ((isLargestSubfieldLinear_iff_eq ⊥ U).mp hlargest).symm
    rw [isSidonSpace_iff_exists_units_smul]
    intro a ha b hb c hc d hd ha0 hb0 hc0 hd0 hab
    let α : Kˣ := Units.mk0 (a * c⁻¹) (mul_ne_zero ha0 (inv_ne_zero hc0))
    by_cases hmem : (α : K) ∈ stabilizerSubfield F K U
    · rw [hstab_eq, IntermediateField.mem_bot] at hmem
      rcases hmem with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        rintro rfl
        simp only [map_zero] at hr
        exact Units.ne_zero α hr.symm
      left
      refine ⟨⟨Units.mk0 r⁻¹ (inv_ne_zero hr0), ?_⟩, ⟨Units.mk0 r hr0, ?_⟩⟩
      · have hac : a = r • c := by
          have : a * c⁻¹ = algebraMap F K r := hr.symm
          rw [mul_inv_eq_iff_eq_mul₀ hc0] at this
          simpa [Algebra.smul_def] using this
        rw [Units.smul_def, Units.val_mk0, hac, inv_smul_smul₀ hr0]
      · have hbd : d = r • b := by
          have hac : a = algebraMap F K r * c := by
            have : a * c⁻¹ = algebraMap F K r := hr.symm
            rw [mul_inv_eq_iff_eq_mul₀ hc0] at this
            exact this
          apply mul_left_cancel₀ hc0
          calc c * d = a * b := hab.symm
            _ = (algebraMap F K r * c) * b := by rw [hac]
            _ = c * (algebraMap F K r * b) := by ring
            _ = c * (r • b) := by rw [Algebra.smul_def]
        simpa [Algebra.smul_def] using hbd.symm
    · have hne : cyclicShift (α : K) U ≠ U :=
        fun heq ↦ hmem ((cyclicShift_eq_self_iff_mem_stabilizerSubfield U α).mp heq)
      have hdist := hmin (cyclicShift (α : K) U) ⟨α, rfl⟩ U (self_mem_cyclicOrbit U) hne
      rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq
        ((finrank_cyclicShift (Units.ne_zero α) U).trans hU) hU] at hdist
      have hle_k : Module.finrank F ↥(cyclicShift (α : K) U ⊓ U) ≤ k :=
        hU ▸ Submodule.finrank_mono inf_le_right
      have hinf_le : Module.finrank F ↥(cyclicShift (α : K) U ⊓ U) ≤ 1 := by omega
      have ha_inf : a ∈ cyclicShift (α : K) U ⊓ U := by
        refine ⟨mem_cyclicShift.mpr ⟨c, hc, ?_⟩, ha⟩
        simp [α, mul_assoc, inv_mul_cancel₀ hc0]
      have hd_inf : d ∈ cyclicShift (α : K) U ⊓ U := by
        refine ⟨mem_cyclicShift.mpr ⟨b, hb, ?_⟩, hd⟩
        have hac_db : a * c⁻¹ = d * b⁻¹ := by
          rw [mul_inv_eq_iff_eq_mul₀ hc0]
          calc a = (a * b) * b⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb0, mul_one]
            _ = (c * d) * b⁻¹ := by rw [hab]
            _ = d * b⁻¹ * c := by ring
        simp [α, hac_db, mul_assoc, inv_mul_cancel₀ hb0]
      have hspan_eq : Submodule.span F {a} = cyclicShift (α : K) U ⊓ U := by
        refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_inf)) ?_
        rw [finrank_span_singleton ha0]
        have hpos : 0 < Module.finrank F ↥(cyclicShift (α : K) U ⊓ U) :=
          Module.finrank_pos_iff.mpr ⟨⟨⟨a, ha_inf⟩, 0, fun h ↦ ha0 (congrArg Subtype.val h)⟩⟩
        omega
      rcases Submodule.mem_span_singleton.mp (hspan_eq ▸ hd_inf) with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hd0 hr.symm
      right
      refine ⟨⟨Units.mk0 r hr0, hr⟩, ⟨Units.mk0 r⁻¹ (inv_ne_zero hr0), ?_⟩⟩
      have hbc : b = r • c := by
        apply mul_left_cancel₀ ha0
        calc a * b = c * d := hab
          _ = c * (r • a) := by rw [hr]
          _ = r • (c * a) := by rw [mul_smul_comm]
          _ = a * (r • c) := by rw [mul_smul_comm, mul_comm c a]
      rw [Units.smul_def, Units.val_mk0, hbc, inv_smul_smul₀ hr0]
  · intro hsidon
    have hstab_eq : stabilizerSubfield F K U = ⊥ := by
      refine le_antisymm (fun α hα ↦ ?_) bot_le
      rcases eq_or_ne α 0 with rfl | hα0
      · exact zero_mem _
      · obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) (by
          intro hbot; rw [hbot, finrank_bot] at hU; omega)
        have hαu : α * u ∈ U := hα u huU
        have hα2u : α * (α * u) ∈ U := hα (α * u) hαu
        have hprod : (α * u) * (α * u) = (α * (α * u)) * u := by ring
        rw [isSidonSpace_iff_exists_units_smul] at hsidon
        have hαu0 : α * u ≠ 0 := mul_ne_zero hα0 hu0
        have hα2u0 : α * (α * u) ≠ 0 := mul_ne_zero hα0 hαu0
        rcases hsidon (α * u) hαu (α * u) hαu (α * (α * u)) hα2u u huU
            hαu0 hαu0 hα2u0 hu0 hprod with ⟨_, ⟨s, hs⟩⟩ | ⟨⟨s, hs⟩, _⟩
        · have hs' : algebraMap F K s * (α * u) = u := by
            rwa [Units.smul_def, Algebra.smul_def] at hs
          have hα_eq : α = algebraMap F K (s⁻¹ : Fˣ) := by
            apply mul_right_cancel₀ hu0
            calc α * u = (algebraMap F K (s⁻¹ : Fˣ) * algebraMap F K s) * (α * u) := by
                  rw [← map_mul, Units.inv_mul, map_one, one_mul]
              _ = algebraMap F K (s⁻¹ : Fˣ) * u := by rw [mul_assoc, hs']
          rw [hα_eq]
          exact IntermediateField.algebraMap_mem _ _
        · have hs' : algebraMap F K s * (α * u) = u := by
            rwa [Units.smul_def, Algebra.smul_def] at hs
          have hα_eq : α = algebraMap F K (s⁻¹ : Fˣ) := by
            apply mul_right_cancel₀ hu0
            calc α * u = (algebraMap F K (s⁻¹ : Fˣ) * algebraMap F K s) * (α * u) := by
                  rw [← map_mul, Units.inv_mul, map_one, one_mul]
              _ = algebraMap F K (s⁻¹ : Fˣ) * u := by rw [mul_assoc, hs']
          rw [hα_eq]
          exact IntermediateField.algebraMap_mem _ _
    have hcard : (cyclicOrbit F K U).ncard =
        (Nat.card F ^ Module.finrank F K - 1) / (Nat.card F - 1) := by
      have h := (card_cyclicOrbit_eq_iff_isLargestSubfieldLinear U ⊥).mp
        ((isLargestSubfieldLinear_iff_eq ⊥ U).mpr hstab_eq.symm)
      simpa [hfin_bot] using h
    have hinf_le : ∀ β : Kˣ, cyclicShift (β : K) U ≠ U →
        Module.finrank F ↥(U ⊓ cyclicShift (β : K) U) ≤ 1 := by
      intro β hβ_ne
      rw [finrank_le_one_iff]
      by_cases hbot : U ⊓ cyclicShift (β : K) U = ⊥
      · refine ⟨0, fun w ↦ ⟨0, Subtype.ext ?_⟩⟩
        have hw : (w : K) ∈ (⊥ : Submodule F K) := hbot ▸ w.2
        have hw0 : (w : K) = 0 := (Submodule.mem_bot F).mp hw
        simp [hw0]
      · obtain ⟨w₀, hw₀_mem, hw₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        refine ⟨⟨w₀, hw₀_mem⟩, fun w ↦ ?_⟩
        rcases eq_or_ne (w : K) 0 with hw0 | hw_ne
        · exact ⟨0, Subtype.ext (by simp [hw0])⟩
        · rcases hw₀_mem with ⟨hw₀U, hw₀_sh⟩
          rcases mem_cyclicShift.mp hw₀_sh with ⟨u₁, hu₁U, hu₁_eq⟩
          rcases w.2 with ⟨hwU, hw_sh⟩
          rcases mem_cyclicShift.mp hw_sh with ⟨u₂, hu₂U, hu₂_eq⟩
          have hu₁0 : u₁ ≠ 0 := by rintro rfl; simp [← hu₁_eq] at hw₀0
          have hu₂0 : u₂ ≠ 0 := by rintro rfl; simp [← hu₂_eq] at hw_ne
          have hmul : w₀ * u₂ = (w : K) * u₁ := by
            calc w₀ * u₂ = ((β : K) * u₁) * u₂ := by rw [hu₁_eq]
              _ = ((β : K) * u₂) * u₁ := mul_right_comm _ _ _
              _ = (w : K) * u₁ := by rw [hu₂_eq]
          rw [isSidonSpace_iff_exists_units_smul] at hsidon
          rcases hsidon w₀ hw₀U u₂ hu₂U (w : K) hwU u₁ hu₁U
              hw₀0 hu₂0 hw_ne hu₁0 hmul with ⟨⟨r, hr⟩, _⟩ | ⟨⟨r, hr⟩, _⟩
          · exact ⟨(r : F), Subtype.ext hr⟩
          · exfalso
            apply hβ_ne
            rw [cyclicShift_eq_self_iff_mem_stabilizerSubfield, hstab_eq, IntermediateField.mem_bot]
            have hr' : algebraMap F K r * w₀ = u₁ := by
              rwa [Units.smul_def, Algebra.smul_def] at hr
            have hβ_eq : (β : K) = algebraMap F K (r⁻¹ : Fˣ) := by
              apply mul_right_cancel₀ hu₁0
              calc (β : K) * u₁ = w₀ := hu₁_eq
                _ = (algebraMap F K (r⁻¹ : Fˣ) * algebraMap F K r) * w₀ := by
                      rw [← map_mul, Units.inv_mul, map_one, one_mul]
                _ = algebraMap F K (r⁻¹ : Fˣ) * u₁ := by rw [mul_assoc, hr']
            exact ⟨(r⁻¹ : Fˣ), hβ_eq.symm⟩
    have hmin_dist : SubspaceCode.IsMinDistCode (2 * k - 2) (cyclicOrbit F K U) := by
      rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩ hne
      dsimp only
      rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq
        (finrank_cyclicShift (Units.ne_zero α₁) U) (finrank_cyclicShift (Units.ne_zero α₂) U)]
      have hshift_eq : Module.finrank F ↥(cyclicShift (α₁ : K) U ⊓ cyclicShift (α₂ : K) U) =
          Module.finrank F ↥(U ⊓ cyclicShift ((α₁⁻¹ * α₂ : Kˣ) : K) U) :=
        finrank_inf_cyclicShift_eq U U
      have hβ_ne : cyclicShift ((α₁⁻¹ * α₂ : Kˣ) : K) U ≠ U := by
        intro heq
        apply hne
        dsimp only
        calc cyclicShift (α₁ : K) U
            = cyclicShift (α₁ : K) (cyclicShift ((α₁⁻¹ * α₂ : Kˣ) : K) U) := by rw [heq]
          _ = cyclicShift ((α₁ * (α₁⁻¹ * α₂) : Kˣ) : K) U := by
              rw [← cyclicShift_mul]; simp
          _ = cyclicShift (α₂ : K) U := by rw [mul_inv_cancel_left]
      have hle := hinf_le (α₁⁻¹ * α₂) hβ_ne
      omega
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) (by
      intro hbot; rw [hbot, finrank_bot] at hU; omega)
    have hlt : Submodule.span F {x} < U := by
      refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxU)) ?_
      intro heq
      have h1 : Module.finrank F ↥(Submodule.span F {x}) = Module.finrank F U :=
        congrArg (fun W : Submodule F K ↦ Module.finrank F W) heq
      rw [finrank_span_singleton hx0, hU] at h1
      omega
    obtain ⟨y, hyU, hy_not_mem⟩ := IsConcreteLE.exists_of_lt hlt
    have hy0 : y ≠ 0 := fun hy ↦ hy_not_mem (hy ▸ Submodule.zero_mem _)
    let β₀ : Kˣ := Units.mk0 (x * y⁻¹) (mul_ne_zero hx0 (inv_ne_zero hy0))
    have hβ₀_ne : cyclicShift (β₀ : K) U ≠ U := by
      intro heq
      have hmem := (cyclicShift_eq_self_iff_mem_stabilizerSubfield U β₀).mp heq
      rw [hstab_eq, IntermediateField.mem_bot] at hmem
      rcases hmem with ⟨r, hr⟩
      have hxy : algebraMap F K r * y = x := by
        have : algebraMap F K r = x * y⁻¹ := hr
        rw [eq_comm, mul_inv_eq_iff_eq_mul₀ hy0] at this
        exact this.symm
      rcases eq_or_ne r 0 with rfl | hr0
      · simp at hxy
        exact hx0 hxy.symm
      · apply hy_not_mem
        rw [Submodule.mem_span_singleton]
        refine ⟨r⁻¹, ?_⟩
        rw [Algebra.smul_def, ← hxy, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr0,
          map_one, one_mul]
    have hx_inf : x ∈ U ⊓ cyclicShift (β₀ : K) U := by
      refine ⟨hxU, mem_cyclicShift.mpr ⟨y, hyU, ?_⟩⟩
      simp [β₀, mul_assoc, inv_mul_cancel₀ hy0]
    have hinf_ge : 1 ≤ Module.finrank F ↥(U ⊓ cyclicShift (β₀ : K) U) :=
      Module.finrank_pos_iff.mpr ⟨⟨⟨x, hx_inf⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
    have hinf_eq_one : Module.finrank F ↥(U ⊓ cyclicShift (β₀ : K) U) = 1 :=
      le_antisymm (hinf_le β₀ hβ₀_ne) hinf_ge
    refine ⟨hcard, hmin_dist, U, self_mem_cyclicOrbit U, cyclicShift (β₀ : K) U,
      ⟨β₀, rfl⟩, hβ₀_ne.symm, ?_⟩
    rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq hU
      ((finrank_cyclicShift (Units.ne_zero β₀) U).trans hU), hinf_eq_one]
    omega

/-- **Multi-orbit code assembly**: given a finite family $\{U_i\}_{i \in I}$ of $k$-dimensional
Sidon spaces ($k \ge 2$) in $K$ such that $\dim_F(U_i \cap \alpha U_j) \le 1$ for all $i \neq j$
and $\alpha \in K^\times$, the orbits $\mathrm{orb}(U_i)$ are pairwise disjoint and their union
$\mathcal{C} = \bigcup_{i \in I} \mathrm{orb}(U_i)$ is a cyclic constant-dimension-$k$ code of
cardinality $|I| \cdot \frac{q^n - 1}{q - 1}$ and minimum subspace distance $2k - 2$ (provided
$I$ is nonempty; if $I$ is empty, $\mathcal{C} = \emptyset$). -/
theorem multiOrbitCode_card_and_isMinDistCode [Finite F] [Finite K] {ι : Type*} [Finite ι]
    {k : ℕ} (hk : 2 ≤ k) (U : ι → Submodule F K)
    (hdim : ∀ i, Module.finrank F (U i) = k)
    (hsidon : ∀ i, IsSidonSpace F (U i))
    (hcross : ∀ i j, i ≠ j → ∀ α : Kˣ, Module.finrank F ↥(U i ⊓ cyclicShift (α : K) (U j)) ≤ 1) :
    let C := ⋃ i, cyclicOrbit F K (U i)
    IsCyclicSubspaceCode F K C ∧
      SubspaceCode.IsConstantDimCode k C ∧
      SubspaceCode.IsMinDistCode (2 * k - 2) C ∧
      C.ncard = Nat.card ι *
        ((Nat.card F ^ Module.finrank F K - 1) / (Nat.card F - 1)) := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite ι
  intro C
  have hdisj : Pairwise fun i j ↦ Disjoint (cyclicOrbit F K (U i)) (cyclicOrbit F K (U j)) := by
    intro i j hij
    apply disjoint_cyclicOrbit_of_not_mem
    rintro ⟨α, hα⟩
    dsimp only at hα
    have hinf := hcross i j hij α
    rw [hα, inf_idem, hdim i] at hinf
    omega
  have hcard_each : ∀ i, (cyclicOrbit F K (U i)).ncard =
      (Nat.card F ^ Module.finrank F K - 1) / (Nat.card F - 1) := fun i ↦
    ((card_cyclicOrbit_and_hasMinSubspaceDist_iff_isSidonSpace hk (hdim i)).mpr (hsidon i)).1
  have hmin_each : ∀ i, HasMinSubspaceDist (2 * k - 2) (cyclicOrbit F K (U i)) := fun i ↦
    ((card_cyclicOrbit_and_hasMinSubspaceDist_iff_isSidonSpace hk (hdim i)).mpr (hsidon i)).2
  refine ⟨isCyclicSubspaceCode_iUnion U, ?_, ?_, ?_⟩
  · intro W hW
    rcases Set.mem_iUnion.mp hW with ⟨i, hi⟩
    exact isConstantDimCode_cyclicOrbit (hdim i) W hi
  · intro W₁ hW₁ W₂ hW₂ hne
    rcases Set.mem_iUnion.mp hW₁ with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hW₂ with ⟨j, hj⟩
    rcases eq_or_ne i j with rfl | hij
    · exact (hmin_each i).1 W₁ hi W₂ hj hne
    · rcases mem_cyclicOrbit_iff.mp hi with ⟨α, rfl⟩
      rcases mem_cyclicOrbit_iff.mp hj with ⟨β, rfl⟩
      rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq
        ((finrank_cyclicShift (Units.ne_zero α) (U i)).trans (hdim i))
        ((finrank_cyclicShift (Units.ne_zero β) (U j)).trans (hdim j)),
        finrank_inf_cyclicShift_eq (U i) (U j)]
      have hle := hcross i j hij (α⁻¹ * β)
      omega
  · have hfin_set : ∀ i ∈ (Set.univ : Set ι), (cyclicOrbit F K (U i)).Finite :=
      fun i _ ↦ Set.toFinite _
    have hdisj_on : (Set.univ : Set ι).PairwiseDisjoint (fun i ↦ cyclicOrbit F K (U i)) :=
      fun i _ j _ hij ↦ hdisj hij
    have hbi : (⋃ i, cyclicOrbit F K (U i)) = ⋃ i ∈ (Set.univ : Set ι), cyclicOrbit F K (U i) := by
      simp
    rw [show C = ⋃ i, cyclicOrbit F K (U i) from rfl, hbi,
      Set.Finite.ncard_biUnion Set.finite_univ hfin_set hdisj_on]
    simp only [hcard_each, finsum_mem_univ]
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]

/-- Attainment corollary for `multiOrbitCode_card_and_isMinDistCode` when the index type is
nonempty. -/
theorem multiOrbitCode_hasMinSubspaceDist [Finite F] [Finite K] {ι : Type*} [Finite ι] [Nonempty ι]
    {k : ℕ} (hk : 2 ≤ k) (U : ι → Submodule F K)
    (hdim : ∀ i, Module.finrank F (U i) = k)
    (hsidon : ∀ i, IsSidonSpace F (U i))
    (hcross : ∀ i j, i ≠ j → ∀ α : Kˣ, Module.finrank F ↥(U i ⊓ cyclicShift (α : K) (U j)) ≤ 1) :
    HasMinSubspaceDist (2 * k - 2) (⋃ i, cyclicOrbit F K (U i)) := by
  obtain ⟨_, _, hmin, _⟩ := multiOrbitCode_card_and_isMinDistCode hk U hdim hsidon hcross
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmin0 := ((card_cyclicOrbit_and_hasMinSubspaceDist_iff_isSidonSpace hk (hdim i₀)).mpr
    (hsidon i₀)).2
  rcases hmin0 with ⟨_, W₁, hW₁, W₂, hW₂, hne, hdist⟩
  exact ⟨hmin, W₁, Set.mem_iUnion.mpr ⟨i₀, hW₁⟩, W₂, Set.mem_iUnion.mpr ⟨i₀, hW₂⟩, hne, hdist⟩

end SidonSpaces

end Papers.arxiv_2305_13913
