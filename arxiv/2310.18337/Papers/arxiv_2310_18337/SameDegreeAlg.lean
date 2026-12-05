module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krassimira Vlachkova, "Testing tensor
   product B\'{e}zier surfaces for coincidence: A comprehensive solution", arXiv:2310.18337
   (v1), https://arxiv.org/abs/2310.18337. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18337.Blossoming
public import Papers.arxiv_2310_18337.SameDegree

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Same-Degree Uniqueness (Lemma 3), Theorem 1, and Algorithm 1 Soundness

Formalizes the equivalence `(k2) ↔ (k10)`, repaired Lemma 3 uniqueness, Theorem 1 (`←` and
exact reparameterization characterizations), the link to Corollary 1 blossoming (`e226`), and
Algorithm 1 (`alg1`) soundness from Section 2.1 of Krassimira Vlachkova, *Testing tensor product
Bézier surfaces for coincidence: A comprehensive solution* (`arXiv:2310.18337v1`), over an
arbitrary real vector space `E` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_18337.sameDegSysK2_iff_sameDegSysK10`,
  `Papers.arxiv_2310_18337.sameDegSysK2_unique`,
  `Papers.arxiv_2310_18337.sameDegSysK10_unique`.
- `Papers.arxiv_2310_18337.gridFlip_three_cor1ControlPoint_eq_reparamTPBAffine`,
  `Papers.arxiv_2310_18337.haveCoincidence_of_gridEq_reparamTPBAffine`,
  `Papers.arxiv_2310_18337.haveCoincidence_of_sameDegSysK10_and_gridEq`,
  `Papers.arxiv_2310_18337.hasAffineReparam_iff_exists_reparamTPBAffine`,
  `Papers.arxiv_2310_18337.hasAffineReparam_iff_exists_sameDegSysK10`,
  `Papers.arxiv_2310_18337.hasDihedralAffineReparam_iff_exists_reparamTPBAffine`,
  `Papers.arxiv_2310_18337.hasDihedralAffineReparam_iff_exists_sameDegSysK10`.
- `Papers.arxiv_2310_18337.SameDegAlgOutcome`,
  `Papers.arxiv_2310_18337.sameDegAlgSharedPatch`,
  `Papers.arxiv_2310_18337.sameDegAlgOutcome`,
  `Papers.arxiv_2310_18337.sameDegAlgSharedPatch_sound`,
  `Papers.arxiv_2310_18337.sameDegAlg_coincidentPart_sound`,
  `Papers.arxiv_2310_18337.not_hasAffineReparam_of_sameDegAlgOutcome_different`.

## Source correspondence

- Lemma 3 and systems `(k2)`, `(k10)` (lines 289–325): `sameDegSysK2_iff_sameDegSysK10`,
  `sameDegSysK2_unique`, `sameDegSysK10_unique`.
- Theorem 1 (lines 328–335): `haveCoincidence_of_sameDegSysK10_and_gridEq`,
  `hasAffineReparam_iff_exists_sameDegSysK10`, `hasDihedralAffineReparam_iff_exists_sameDegSysK10`.
- Corollary 1 blossoming equivalence (lines 350–355):
  `gridFlip_three_cor1ControlPoint_eq_reparamTPBAffine`.
- Algorithm 1 (lines 360–394): `SameDegAlgOutcome`, `sameDegAlgSharedPatch`,
  `sameDegAlgOutcome`, `sameDegAlgSharedPatch_sound`, `sameDegAlg_coincidentPart_sound`,
  `not_hasAffineReparam_of_sameDegAlgOutcome_different`.

## Formalization Notes

- Remark 5 and Lemma 3 (lines 163–165, 299–325): `IsIrreducibleTPB` neither guarantees
  `tpbRho ≠ 0` nor linear independence of `{tpbRho, tpbRho10}` or `{tpbRho, tpbRho01}`, and
  `(k10) → (k2)` requires `κ ≠ 0`. Uniqueness is repaired under `1 ≤ n`, `1 ≤ m`,
  `tpbRho p₁ ≠ 0`, `tpbRho p₂ ≠ 0`, `LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁]`, and
  `LinearIndependent ℝ ![tpbRho p₁, tpbRho01 p₁]`.
- Theorem 1 (`→`, lines 328–335): `HaveCoincidence` does not imply `HasAffineReparam`; only
  the sound `←` directions and the exact characterizations of `HasAffineReparam` /
  `HasDihedralAffineReparam` hold.
- Algorithm 1 (lines 360–394): Step 5 lists eight symmetries even when `n ≠ m` (where only the
  four flips exist, captured by `GridEqUpToSymm`), omits `gridTranspose` when solving `(k10)`
  for `n = m`, and line 388 prints $D = \emptyset$ for the shared domain $G = \emptyset$.
-/

public section

namespace Papers.arxiv_2310_18337

section EquivalenceAndLemma3

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Equivalence `(k2) ↔ (k10)` for `1 ≤ n`, `1 ≤ m`, and `κ ≠ 0`. -/
theorem sameDegSysK2_iff_sameDegSysK10 {n m : ℕ} {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {κ a b c d : ℝ} (hκ : κ ≠ 0) :
    SameDegSysK2 p₁ p₂ κ a b c d ↔ SameDegSysK10 p₁ p₂ κ a b c d := by
  rw [sameDegSysK2_iff, sameDegSysK10_iff]
  constructor
  · rintro ⟨hρ, h10, h01, hkap⟩
    refine ⟨hρ, ?_, ?_, hkap⟩
    · have hba : (b - a) * ((b - a) ^ (n - 1) * (d - c) ^ m) = κ := by
        calc (b - a) * ((b - a) ^ (n - 1) * (d - c) ^ m)
            = ((b - a) * (b - a) ^ (n - 1)) * (d - c) ^ m := by ring
          _ = (b - a) ^ ((n - 1) + 1) * (d - c) ^ m := by rw [pow_succ']
          _ = (b - a) ^ n * (d - c) ^ m := by rw [Nat.sub_add_cancel hn]
          _ = κ := hkap.symm
      calc b • tpbRho10 p₂ - a • (tpbRho p₂ + tpbRho10 p₂)
          = (b - a) • tpbRho10 p₂ - a • tpbRho p₂ := by
            rw [sub_smul, smul_add]; module
        _ = (b - a) • (((b - a) ^ (n - 1) * (d - c) ^ m) •
              (a • tpbRho p₁ + tpbRho10 p₁)) - a • (κ • tpbRho p₁) := by rw [h10, hρ]
        _ = ((b - a) * ((b - a) ^ (n - 1) * (d - c) ^ m)) •
              (a • tpbRho p₁ + tpbRho10 p₁) - (a * κ) • tpbRho p₁ := by
            rw [smul_smul, smul_smul]
        _ = κ • (a • tpbRho p₁ + tpbRho10 p₁) - (a * κ) • tpbRho p₁ := by rw [hba]
        _ = κ • tpbRho10 p₁ := by
            rw [smul_add, smul_smul]; module
    · have hdc : (d - c) * ((b - a) ^ n * (d - c) ^ (m - 1)) = κ := by
        calc (d - c) * ((b - a) ^ n * (d - c) ^ (m - 1))
            = (b - a) ^ n * ((d - c) * (d - c) ^ (m - 1)) := by ring
          _ = (b - a) ^ n * (d - c) ^ ((m - 1) + 1) := by rw [pow_succ']
          _ = (b - a) ^ n * (d - c) ^ m := by rw [Nat.sub_add_cancel hm]
          _ = κ := hkap.symm
      calc d • tpbRho01 p₂ - c • (tpbRho p₂ + tpbRho01 p₂)
          = (d - c) • tpbRho01 p₂ - c • tpbRho p₂ := by
            rw [sub_smul, smul_add]; module
        _ = (d - c) • (((b - a) ^ n * (d - c) ^ (m - 1)) •
              (c • tpbRho p₁ + tpbRho01 p₁)) - c • (κ • tpbRho p₁) := by rw [h01, hρ]
        _ = ((d - c) * ((b - a) ^ n * (d - c) ^ (m - 1))) •
              (c • tpbRho p₁ + tpbRho01 p₁) - (c * κ) • tpbRho p₁ := by
            rw [smul_smul, smul_smul]
        _ = κ • (c • tpbRho p₁ + tpbRho01 p₁) - (c * κ) • tpbRho p₁ := by rw [hdc]
        _ = κ • tpbRho01 p₁ := by
            rw [smul_add, smul_smul]; module
  · rintro ⟨hρ, h10, h01, hkap⟩
    have hba0 : b - a ≠ 0 := by
      intro h0
      apply hκ
      rw [hkap, h0, zero_pow (by omega), zero_mul]
    have hdc0 : d - c ≠ 0 := by
      intro h0
      apply hκ
      rw [hkap, h0, zero_pow (by omega), mul_zero]
    have hba : (b - a) * ((b - a) ^ (n - 1) * (d - c) ^ m) = κ := by
      calc (b - a) * ((b - a) ^ (n - 1) * (d - c) ^ m)
          = ((b - a) * (b - a) ^ (n - 1)) * (d - c) ^ m := by ring
        _ = (b - a) ^ ((n - 1) + 1) * (d - c) ^ m := by rw [pow_succ']
        _ = (b - a) ^ n * (d - c) ^ m := by rw [Nat.sub_add_cancel hn]
        _ = κ := hkap.symm
    have hdc : (d - c) * ((b - a) ^ n * (d - c) ^ (m - 1)) = κ := by
      calc (d - c) * ((b - a) ^ n * (d - c) ^ (m - 1))
          = (b - a) ^ n * ((d - c) * (d - c) ^ (m - 1)) := by ring
        _ = (b - a) ^ n * (d - c) ^ ((m - 1) + 1) := by rw [pow_succ']
        _ = (b - a) ^ n * (d - c) ^ m := by rw [Nat.sub_add_cancel hm]
        _ = κ := hkap.symm
    refine ⟨hρ, ?_, ?_, hkap⟩
    · have hmul : (b - a) • tpbRho10 p₂ =
          (b - a) • (((b - a) ^ (n - 1) * (d - c) ^ m) • (a • tpbRho p₁ + tpbRho10 p₁)) := by
        calc (b - a) • tpbRho10 p₂
            = (b • tpbRho10 p₂ - a • (tpbRho p₂ + tpbRho10 p₂)) + a • tpbRho p₂ := by
              rw [sub_smul, smul_add]; module
          _ = κ • tpbRho10 p₁ + a • (κ • tpbRho p₁) := by rw [h10, hρ]
          _ = κ • (a • tpbRho p₁ + tpbRho10 p₁) := by
              rw [smul_add, smul_smul]; module
          _ = ((b - a) * ((b - a) ^ (n - 1) * (d - c) ^ m)) •
                (a • tpbRho p₁ + tpbRho10 p₁) := by rw [hba]
          _ = (b - a) • (((b - a) ^ (n - 1) * (d - c) ^ m) •
                (a • tpbRho p₁ + tpbRho10 p₁)) := by rw [smul_smul]
      have hinv := congrArg ((b - a)⁻¹ • ·) hmul
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hba0, one_smul, one_smul] at hinv
      exact hinv
    · have hmul : (d - c) • tpbRho01 p₂ =
          (d - c) • (((b - a) ^ n * (d - c) ^ (m - 1)) • (c • tpbRho p₁ + tpbRho01 p₁)) := by
        calc (d - c) • tpbRho01 p₂
            = (d • tpbRho01 p₂ - c • (tpbRho p₂ + tpbRho01 p₂)) + c • tpbRho p₂ := by
              rw [sub_smul, smul_add]; module
          _ = κ • tpbRho01 p₁ + c • (κ • tpbRho p₁) := by rw [h01, hρ]
          _ = κ • (c • tpbRho p₁ + tpbRho01 p₁) := by
              rw [smul_add, smul_smul]; module
          _ = ((d - c) * ((b - a) ^ n * (d - c) ^ (m - 1))) •
                (c • tpbRho p₁ + tpbRho01 p₁) := by rw [hdc]
          _ = (d - c) • (((b - a) ^ n * (d - c) ^ (m - 1)) •
                (c • tpbRho p₁ + tpbRho01 p₁)) := by rw [smul_smul]
      have hinv := congrArg ((d - c)⁻¹ • ·) hmul
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hdc0, one_smul, one_smul] at hinv
      exact hinv

private lemma eq_zero_of_linearIndependent_pair {u v : E}
    (hli : LinearIndependent ℝ ![u, v]) {r₁ r₂ : ℝ} (hsum : r₁ • u + r₂ • v = 0) :
    r₁ = 0 ∧ r₂ = 0 := by
  have h := Fintype.linearIndependent_iff.mp hli ![r₁, r₂] (by simpa [Fin.sum_univ_two] using hsum)
  exact ⟨h 0, h 1⟩

/-- Repaired Lemma 3 (`(k2)`): uniqueness of solutions under positivity of degrees, nonzero top
corner differences, and linear independence of `{ρ₁, ρ₁^{1,0}}` and `{ρ₁, ρ₁^{0,1}}`. -/
theorem sameDegSysK2_unique {n m : ℕ} {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hρ₁ : tpbRho p₁ ≠ 0) (hρ₂ : tpbRho p₂ ≠ 0)
    (h10 : LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁])
    (h01 : LinearIndependent ℝ ![tpbRho p₁, tpbRho01 p₁])
    {κ₁ a₁ b₁ c₁ d₁ κ₂ a₂ b₂ c₂ d₂ : ℝ}
    (hs₁ : SameDegSysK2 p₁ p₂ κ₁ a₁ b₁ c₁ d₁)
    (hs₂ : SameDegSysK2 p₁ p₂ κ₂ a₂ b₂ c₂ d₂) :
    κ₁ = κ₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  rw [sameDegSysK2_iff] at hs₁ hs₂
  rcases hs₁ with ⟨hρs₁, h10s₁, h01s₁, hkap₁⟩
  rcases hs₂ with ⟨hρs₂, h10s₂, h01s₂, hkap₂⟩
  have hκeq : κ₁ = κ₂ := by
    have hdiff : (κ₁ - κ₂) • tpbRho p₁ = 0 := by
      rw [sub_smul, ← hρs₁, ← hρs₂, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hρ₁)
  subst hκeq
  have hκ0 : κ₁ ≠ 0 := by
    intro h0
    apply hρ₂
    rw [hρs₁, h0, zero_smul]
  let α₁ : ℝ := (b₁ - a₁) ^ (n - 1) * (d₁ - c₁) ^ m
  let α₂ : ℝ := (b₂ - a₂) ^ (n - 1) * (d₂ - c₂) ^ m
  have hba₁ : (b₁ - a₁) * α₁ = κ₁ := by
    calc (b₁ - a₁) * α₁ = ((b₁ - a₁) * (b₁ - a₁) ^ (n - 1)) * (d₁ - c₁) ^ m := by ring
      _ = (b₁ - a₁) ^ ((n - 1) + 1) * (d₁ - c₁) ^ m := by rw [pow_succ']
      _ = κ₁ := by rw [Nat.sub_add_cancel hn, hkap₁]
  have hba₂ : (b₂ - a₂) * α₂ = κ₁ := by
    calc (b₂ - a₂) * α₂ = ((b₂ - a₂) * (b₂ - a₂) ^ (n - 1)) * (d₂ - c₂) ^ m := by ring
      _ = (b₂ - a₂) ^ ((n - 1) + 1) * (d₂ - c₂) ^ m := by rw [pow_succ']
      _ = κ₁ := by rw [Nat.sub_add_cancel hn, hkap₂]
  have hα₁0 : α₁ ≠ 0 := fun h0 ↦ hκ0 (by rw [← hba₁, h0, mul_zero])
  have hlin10 : (α₁ * a₁ - α₂ * a₂) • tpbRho p₁ + (α₁ - α₂) • tpbRho10 p₁ = 0 := by
    have heq : α₁ • (a₁ • tpbRho p₁ + tpbRho10 p₁) = α₂ • (a₂ • tpbRho p₁ + tpbRho10 p₁) :=
      h10s₁.symm.trans h10s₂
    have hsub := sub_eq_zero.mpr heq
    calc (α₁ * a₁ - α₂ * a₂) • tpbRho p₁ + (α₁ - α₂) • tpbRho10 p₁
        = α₁ • (a₁ • tpbRho p₁ + tpbRho10 p₁) - α₂ • (a₂ • tpbRho p₁ + tpbRho10 p₁) := by
          simp only [smul_add, smul_smul]; module
      _ = 0 := hsub
  rcases eq_zero_of_linearIndependent_pair h10 hlin10 with ⟨ha_diff, hα_diff⟩
  have hαeq : α₁ = α₂ := sub_eq_zero.mp hα_diff
  have haeq : a₁ = a₂ := by
    have : α₁ * (a₁ - a₂) = 0 := by
      calc α₁ * (a₁ - a₂) = α₁ * a₁ - α₂ * a₂ := by rw [← hαeq]; ring
        _ = 0 := ha_diff
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hα₁0)
  have hbeq : b₁ = b₂ := by
    have : α₁ * (b₁ - b₂) = 0 := by
      calc α₁ * (b₁ - b₂) = (b₁ - a₁) * α₁ - (b₂ - a₂) * α₂ := by rw [hαeq, haeq]; ring
        _ = κ₁ - κ₁ := by rw [hba₁, hba₂]
        _ = 0 := sub_self _
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hα₁0)
  let β₁ : ℝ := (b₁ - a₁) ^ n * (d₁ - c₁) ^ (m - 1)
  let β₂ : ℝ := (b₂ - a₂) ^ n * (d₂ - c₂) ^ (m - 1)
  have hdc₁ : (d₁ - c₁) * β₁ = κ₁ := by
    calc (d₁ - c₁) * β₁ = (b₁ - a₁) ^ n * ((d₁ - c₁) * (d₁ - c₁) ^ (m - 1)) := by ring
      _ = (b₁ - a₁) ^ n * (d₁ - c₁) ^ ((m - 1) + 1) := by rw [pow_succ']
      _ = κ₁ := by rw [Nat.sub_add_cancel hm, hkap₁]
  have hdc₂ : (d₂ - c₂) * β₂ = κ₁ := by
    calc (d₂ - c₂) * β₂ = (b₂ - a₂) ^ n * ((d₂ - c₂) * (d₂ - c₂) ^ (m - 1)) := by ring
      _ = (b₂ - a₂) ^ n * (d₂ - c₂) ^ ((m - 1) + 1) := by rw [pow_succ']
      _ = κ₁ := by rw [Nat.sub_add_cancel hm, hkap₂]
  have hβ₁0 : β₁ ≠ 0 := fun h0 ↦ hκ0 (by rw [← hdc₁, h0, mul_zero])
  have hlin01 : (β₁ * c₁ - β₂ * c₂) • tpbRho p₁ + (β₁ - β₂) • tpbRho01 p₁ = 0 := by
    have heq : β₁ • (c₁ • tpbRho p₁ + tpbRho01 p₁) = β₂ • (c₂ • tpbRho p₁ + tpbRho01 p₁) :=
      h01s₁.symm.trans h01s₂
    have hsub := sub_eq_zero.mpr heq
    calc (β₁ * c₁ - β₂ * c₂) • tpbRho p₁ + (β₁ - β₂) • tpbRho01 p₁
        = β₁ • (c₁ • tpbRho p₁ + tpbRho01 p₁) - β₂ • (c₂ • tpbRho p₁ + tpbRho01 p₁) := by
          simp only [smul_add, smul_smul]; module
      _ = 0 := hsub
  rcases eq_zero_of_linearIndependent_pair h01 hlin01 with ⟨hc_diff, hβ_diff⟩
  have hβeq : β₁ = β₂ := sub_eq_zero.mp hβ_diff
  have hceq : c₁ = c₂ := by
    have : β₁ * (c₁ - c₂) = 0 := by
      calc β₁ * (c₁ - c₂) = β₁ * c₁ - β₂ * c₂ := by rw [← hβeq]; ring
        _ = 0 := hc_diff
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hβ₁0)
  have hdeq : d₁ = d₂ := by
    have : β₁ * (d₁ - d₂) = 0 := by
      calc β₁ * (d₁ - d₂) = (d₁ - c₁) * β₁ - (d₂ - c₂) * β₂ := by rw [hβeq, hceq]; ring
        _ = κ₁ - κ₁ := by rw [hdc₁, hdc₂]
        _ = 0 := sub_self _
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hβ₁0)
  exact ⟨rfl, haeq, hbeq, hceq, hdeq⟩

/-- Repaired Lemma 3 (`(k10)`): uniqueness of solutions under the same repaired hypotheses. -/
theorem sameDegSysK10_unique {n m : ℕ} {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hρ₁ : tpbRho p₁ ≠ 0) (hρ₂ : tpbRho p₂ ≠ 0)
    (h10 : LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁])
    (h01 : LinearIndependent ℝ ![tpbRho p₁, tpbRho01 p₁])
    {κ₁ a₁ b₁ c₁ d₁ κ₂ a₂ b₂ c₂ d₂ : ℝ}
    (hs₁ : SameDegSysK10 p₁ p₂ κ₁ a₁ b₁ c₁ d₁)
    (hs₂ : SameDegSysK10 p₁ p₂ κ₂ a₂ b₂ c₂ d₂) :
    κ₁ = κ₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  have hκ₁ : κ₁ ≠ 0 := by
    intro h0
    apply hρ₂
    rw [(sameDegSysK10_iff p₁ p₂ κ₁ a₁ b₁ c₁ d₁).mp hs₁ |>.1, h0, zero_smul]
  have hκ₂ : κ₂ ≠ 0 := by
    intro h0
    apply hρ₂
    rw [(sameDegSysK10_iff p₁ p₂ κ₂ a₂ b₂ c₂ d₂).mp hs₂ |>.1, h0, zero_smul]
  exact sameDegSysK2_unique hn hm hρ₁ hρ₂ h10 h01
    ((sameDegSysK2_iff_sameDegSysK10 hn hm hκ₁).mpr hs₁)
    ((sameDegSysK2_iff_sameDegSysK10 hn hm hκ₂).mpr hs₂)

end EquivalenceAndLemma3

section Theorem1AndAlgorithm1

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Corollary 1 blossoming (`e226` with `gridFlip 3`) computes the exact control polygon
`reparamTPBAffine p₁ a b c d`. -/
theorem gridFlip_three_cor1ControlPoint_eq_reparamTPBAffine {n m : ℕ}
    (p₁ : Fin (n + 1) → Fin (m + 1) → E) (a b c d : ℝ) :
    gridFlip 3 (cor1ControlPoint (tpbMonomialCoeff p₁) a b c d) = reparamTPBAffine p₁ a b c d := by
  refine (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ ?_
  rw [evalTPB_gridFlip_three_cor1ControlPoint_tpbMonomialCoeff, evalTPB_reparamTPBAffine]

/-- Control polygon agreement (up to `GridEqUpToSymm`) with `reparamTPBAffine p₁ a b c d`
implies `HaveCoincidence p₁ p₂`. -/
theorem haveCoincidence_of_gridEq_reparamTPBAffine {n m : ℕ}
    {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E} {a b c d : ℝ}
    (hgrid : GridEqUpToSymm p₂ (reparamTPBAffine p₁ a b c d)) :
    HaveCoincidence p₁ p₂ := by
  have hcoin : HaveCoincidence p₁ (reparamTPBAffine p₁ a b c d) :=
    haveCoincidence_of_hasAffineReparam
      ((hasAffineReparam_iff p₁ (reparamTPBAffine p₁ a b c d)).mpr
        ⟨a, b, c, d, fun s t ↦ evalTPB_reparamTPBAffine p₁ a b c d s t⟩)
  rw [haveCoincidence_iff] at hcoin ⊢
  rcases hcoin with ⟨N, M, p, h1, h2⟩
  refine ⟨N, M, p, h1, ?_⟩
  rwa [tpbLocus_eq_of_gridEqUpToSymm hgrid]

/-- Theorem 1 (`←`): if system `(k10)` is consistent and every solution yields a reparameterized
control polygon matching `p₂` up to `GridEqUpToSymm`, then `HaveCoincidence p₁ p₂`. -/
theorem haveCoincidence_of_sameDegSysK10_and_gridEq {n m : ℕ}
    {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E}
    (hcons : ∃ κ a b c d : ℝ, SameDegSysK10 p₁ p₂ κ a b c d)
    (hgrid : ∀ κ a b c d : ℝ, SameDegSysK10 p₁ p₂ κ a b c d →
      GridEqUpToSymm p₂ (reparamTPBAffine p₁ a b c d)) :
    HaveCoincidence p₁ p₂ := by
  rcases hcons with ⟨κ, a, b, c, d, hsys⟩
  exact haveCoincidence_of_gridEq_reparamTPBAffine (hgrid κ a b c d hsys)

/-- Exact control-polygon characterization of `HasAffineReparam` for same-degree surfaces. -/
theorem hasAffineReparam_iff_exists_reparamTPBAffine {n m : ℕ}
    (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E) :
    HasAffineReparam p₁ p₂ ↔ ∃ a b c d : ℝ, p₂ = reparamTPBAffine p₁ a b c d := by
  rw [hasAffineReparam_iff]
  constructor
  · rintro ⟨a, b, c, d, heq⟩
    refine ⟨a, b, c, d, (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ ?_⟩
    rw [evalTPB_reparamTPBAffine]
    exact heq s t
  · rintro ⟨a, b, c, d, rfl⟩
    exact ⟨a, b, c, d, fun s t ↦ evalTPB_reparamTPBAffine p₁ a b c d s t⟩

private lemma sameDegSysK10_of_sameDegSysK2 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E} {κ a b c d : ℝ}
    (h : SameDegSysK2 p₁ p₂ κ a b c d) : SameDegSysK10 p₁ p₂ κ a b c d := by
  rw [sameDegSysK2_iff] at h
  rcases h with ⟨hρ, h10, h01, hkap⟩
  have hba : (b - a) * ((b - a) ^ (n - 1) * (d - c) ^ m) = κ := by
    calc (b - a) * ((b - a) ^ (n - 1) * (d - c) ^ m)
        = ((b - a) * (b - a) ^ (n - 1)) * (d - c) ^ m := by ring
      _ = (b - a) ^ ((n - 1) + 1) * (d - c) ^ m := by rw [pow_succ']
      _ = κ := by rw [Nat.sub_add_cancel hn, hkap]
  have hdc : (d - c) * ((b - a) ^ n * (d - c) ^ (m - 1)) = κ := by
    calc (d - c) * ((b - a) ^ n * (d - c) ^ (m - 1))
        = (b - a) ^ n * ((d - c) * (d - c) ^ (m - 1)) := by ring
      _ = (b - a) ^ n * (d - c) ^ ((m - 1) + 1) := by rw [pow_succ']
      _ = κ := by rw [Nat.sub_add_cancel hm, hkap]
  rw [sameDegSysK10_iff]
  refine ⟨hρ, ?_, ?_, hkap⟩
  · calc b • tpbRho10 p₂ - a • (tpbRho p₂ + tpbRho10 p₂)
        = (b - a) • tpbRho10 p₂ - a • tpbRho p₂ := by rw [sub_smul, smul_add]; module
      _ = ((b - a) * ((b - a) ^ (n - 1) * (d - c) ^ m)) •
            (a • tpbRho p₁ + tpbRho10 p₁) - (a * κ) • tpbRho p₁ := by
          rw [h10, hρ, smul_smul, smul_smul]
      _ = κ • (a • tpbRho p₁ + tpbRho10 p₁) - (a * κ) • tpbRho p₁ := by rw [hba]
      _ = κ • tpbRho10 p₁ := by rw [smul_add, smul_smul]; module
  · calc d • tpbRho01 p₂ - c • (tpbRho p₂ + tpbRho01 p₂)
        = (d - c) • tpbRho01 p₂ - c • tpbRho p₂ := by rw [sub_smul, smul_add]; module
      _ = ((d - c) * ((b - a) ^ n * (d - c) ^ (m - 1))) •
            (c • tpbRho p₁ + tpbRho01 p₁) - (c * κ) • tpbRho p₁ := by
          rw [h01, hρ, smul_smul, smul_smul]
      _ = κ • (c • tpbRho p₁ + tpbRho01 p₁) - (c * κ) • tpbRho p₁ := by rw [hdc]
      _ = κ • tpbRho01 p₁ := by rw [smul_add, smul_smul]; module

/-- Exact Theorem 1 characterization of `HasAffineReparam` via `(k10)` and `reparamTPBAffine`
(`1 ≤ n`, `1 ≤ m`). -/
theorem hasAffineReparam_iff_exists_sameDegSysK10 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E) :
    HasAffineReparam p₁ p₂ ↔
      ∃ κ a b c d : ℝ, SameDegSysK10 p₁ p₂ κ a b c d ∧ p₂ = reparamTPBAffine p₁ a b c d := by
  constructor
  · intro h
    rw [hasAffineReparam_iff] at h
    rcases h with ⟨a, b, c, d, heq⟩
    refine ⟨(b - a) ^ n * (d - c) ^ m, a, b, c, d,
      sameDegSysK10_of_sameDegSysK2 hn hm (sameDegSysK2_of_affineReparam hn hm heq),
      (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ ?_⟩
    rw [evalTPB_reparamTPBAffine]
    exact heq s t
  · rintro ⟨_, a, b, c, d, _, hp₂⟩
    exact (hasAffineReparam_iff_exists_reparamTPBAffine p₁ p₂).mpr ⟨a, b, c, d, hp₂⟩

/-- Exact control-polygon characterization of `HasDihedralAffineReparam` for same-degree
surfaces. -/
theorem hasDihedralAffineReparam_iff_exists_reparamTPBAffine {n m : ℕ}
    (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E) :
    HasDihedralAffineReparam p₁ p₂ ↔
      (∃ a b c d : ℝ, p₂ = reparamTPBAffine p₁ a b c d) ∨
      ∃ (h : n = m) (a b c d : ℝ),
        gridTranspose (h ▸ p₂) = reparamTPBAffine (h ▸ p₁) a b c d := by
  rw [hasDihedralAffineReparam_iff, hasAffineReparam_iff_exists_reparamTPBAffine]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨h, a, b, c, d, heq⟩
    subst h
    refine ⟨rfl, a, b, c, d, (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ ?_⟩
    rw [evalTPB_gridTranspose, evalTPB_reparamTPBAffine]
    exact heq t s
  · rintro ⟨h, a, b, c, d, hgrid⟩
    subst h
    refine ⟨rfl, a, b, c, d, fun s t ↦ ?_⟩
    have h1 := congrArg (fun q ↦ evalTPB q t s) hgrid
    rw [evalTPB_gridTranspose, evalTPB_reparamTPBAffine] at h1
    exact h1

/-- Exact Theorem 1 characterization of `HasDihedralAffineReparam` via `(k10)` and
`reparamTPBAffine` (`1 ≤ n`, `1 ≤ m`). -/
theorem hasDihedralAffineReparam_iff_exists_sameDegSysK10 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E) :
    HasDihedralAffineReparam p₁ p₂ ↔
      (∃ κ a b c d : ℝ, SameDegSysK10 p₁ p₂ κ a b c d ∧ p₂ = reparamTPBAffine p₁ a b c d) ∨
      ∃ (h : n = m) (κ a b c d : ℝ),
        SameDegSysK10 (h ▸ p₁) (gridTranspose (h ▸ p₂)) κ a b c d ∧
        gridTranspose (h ▸ p₂) = reparamTPBAffine (h ▸ p₁) a b c d := by
  rw [hasDihedralAffineReparam_iff]
  refine or_congr (hasAffineReparam_iff_exists_sameDegSysK10 hn hm p₁ p₂) ⟨?_, ?_⟩
  · rintro ⟨h, a, b, c, d, heq⟩
    subst h
    have haff : HasAffineReparam p₁ (gridTranspose p₂) :=
      (hasAffineReparam_iff p₁ (gridTranspose p₂)).mpr
        ⟨a, b, c, d, fun s t ↦ by rw [evalTPB_gridTranspose]; exact heq t s⟩
    rcases (hasAffineReparam_iff_exists_sameDegSysK10 hn hm p₁ (gridTranspose p₂)).mp haff
      with ⟨κ, a', b', c', d', hsys, hpoly⟩
    exact ⟨rfl, κ, a', b', c', d', hsys, hpoly⟩
  · rintro ⟨h, κ, a, b, c, d, _, hpoly⟩
    subst h
    refine ⟨rfl, a, b, c, d, fun s t ↦ ?_⟩
    have h1 := congrArg (fun q ↦ evalTPB q t s) hpoly
    rw [evalTPB_gridTranspose, evalTPB_reparamTPBAffine] at h1
    exact h1

/-- Output of Algorithm 1 for two degree-`(n, m)` TPB surfaces `p₁` and `p₂`. -/
inductive SameDegAlgOutcome (E : Type*) (n m : ℕ) : Type _ where
  /-- Outcome (i): the surfaces are reported as different. -/
  | different
  /-- Outcome (ii): the surfaces have affine coincidence with empty shared parameter domain. -/
  | disjoint
  /-- Outcome (iii): the surfaces have a coincident part given by control polygon `patch`. -/
  | coincidentPart (patch : Fin (n + 1) → Fin (m + 1) → E)

/-- Shared-domain TPB patch computed in Step 6 of Algorithm 1 over `[0, 1]² ∩ [a, b] × [c, d]`. -/
noncomputable def sameDegAlgSharedPatch {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a b c d : ℝ) : Fin (n + 1) → Fin (m + 1) → E :=
  reparamTPBAffine p₁ (max 0 (min a b)) (min 1 (max a b)) (max 0 (min c d)) (min 1 (max c d))

/-- Definitional unfolding of `sameDegAlgSharedPatch`. -/
lemma sameDegAlgSharedPatch_def {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a b c d : ℝ) :
    sameDegAlgSharedPatch p₁ a b c d =
      reparamTPBAffine p₁ (max 0 (min a b)) (min 1 (max a b))
        (max 0 (min c d)) (min 1 (max c d)) := by rfl

/-- Procedure of Algorithm 1 (Steps 1–6) comparing two degree-`(n, m)` TPB surfaces `p₁`, `p₂`. -/
noncomputable def sameDegAlgOutcome {n m : ℕ} (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E) :
    SameDegAlgOutcome E n m := by
  classical
  exact if _ : Collinear ℝ ({0, tpbRho p₁, tpbRho p₂} : Set E) ∧
      Coplanar ℝ ({0, tpbRho p₁, tpbRho p₂, tpbRho10 p₁, tpbRho10 p₂} : Set E) ∧
      Coplanar ℝ ({0, tpbRho p₁, tpbRho p₂, tpbRho01 p₁, tpbRho01 p₂} : Set E) then
    if hsol : ∃ q : ℝ × ℝ × ℝ × ℝ × ℝ,
        SameDegSysK10 p₁ p₂ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧
        GridEqUpToSymm p₂ (reparamTPBAffine p₁ q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) then
      let q := hsol.choose
      if max 0 (min q.2.1 q.2.2.1) ≤ min 1 (max q.2.1 q.2.2.1) ∧
          max 0 (min q.2.2.2.1 q.2.2.2.2) ≤ min 1 (max q.2.2.2.1 q.2.2.2.2) then
        .coincidentPart (sameDegAlgSharedPatch p₁ q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      else
        .disjoint
    else
      .different
  else
    .different

/-- Soundness of the shared-domain patch constructed in Step 6 of Algorithm 1. -/
theorem sameDegAlgSharedPatch_sound {n m : ℕ} {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E}
    {a b c d : ℝ} (hgrid : GridEqUpToSymm p₂ (reparamTPBAffine p₁ a b c d))
    (hu : max 0 (min a b) ≤ min 1 (max a b)) (hv : max 0 (min c d) ≤ min 1 (max c d)) :
    HaveCoincidence p₁ p₂ ∧ HaveCoincidentPart p₁ p₂ ∧
      (tpbLocus (sameDegAlgSharedPatch p₁ a b c d)).Nonempty ∧
      tpbLocus (sameDegAlgSharedPatch p₁ a b c d) ⊆ tpbLocus p₁ ∩ tpbLocus p₂ := by
  have hsub : tpbLocus (sameDegAlgSharedPatch p₁ a b c d) ⊆ tpbLocus p₁ ∩ tpbLocus p₂ := by
    intro x hx
    rw [sameDegAlgSharedPatch_def, tpbLocus_reparamTPBAffine, min_eq_left hu, max_eq_right hu,
      min_eq_left hv, max_eq_right hv] at hx
    rcases hx with ⟨u, huI, v, hvI, rfl⟩
    refine ⟨evalTPB_mem_tpbLocus p₁ ⟨(le_max_left 0 _).trans huI.1,
        huI.2.trans (min_le_left 1 _)⟩
      ⟨(le_max_left 0 _).trans hvI.1, hvI.2.trans (min_le_left 1 _)⟩, ?_⟩
    rw [tpbLocus_eq_of_gridEqUpToSymm hgrid, tpbLocus_reparamTPBAffine]
    exact ⟨u, ⟨(le_max_right 0 _).trans huI.1, huI.2.trans (min_le_right 1 _)⟩,
      v, ⟨(le_max_right 0 _).trans hvI.1, hvI.2.trans (min_le_right 1 _)⟩, rfl⟩
  have hne : (tpbLocus (sameDegAlgSharedPatch p₁ a b c d)).Nonempty :=
    ⟨_, evalTPB_mem_tpbLocus _ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩⟩
  have hpart : HaveCoincidentPart p₁ p₂ :=
    (haveCoincidentPart_iff p₁ p₂).mpr
      ⟨haveCoincidence_of_gridEq_reparamTPBAffine hgrid, hne.mono hsub⟩
  exact ⟨haveCoincidence_of_gridEq_reparamTPBAffine hgrid, hpart, hne, hsub⟩

/-- Algorithm 1 soundness: whenever `sameDegAlgOutcome p₁ p₂ = .coincidentPart patch`, `p₁` and
`p₂` have coincidence and a coincident part, and `tpbLocus patch` is nonempty inside
`tpbLocus p₁ ∩ tpbLocus p₂`. -/
theorem sameDegAlg_coincidentPart_sound {n m : ℕ} {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E}
    {patch : Fin (n + 1) → Fin (m + 1) → E}
    (hout : sameDegAlgOutcome p₁ p₂ = .coincidentPart patch) :
    HaveCoincidence p₁ p₂ ∧ HaveCoincidentPart p₁ p₂ ∧
      (tpbLocus patch).Nonempty ∧ tpbLocus patch ⊆ tpbLocus p₁ ∩ tpbLocus p₂ := by
  classical
  unfold sameDegAlgOutcome at hout
  dsimp only at hout
  by_cases hcol : Collinear ℝ ({0, tpbRho p₁, tpbRho p₂} : Set E) ∧
      Coplanar ℝ ({0, tpbRho p₁, tpbRho p₂, tpbRho10 p₁, tpbRho10 p₂} : Set E) ∧
      Coplanar ℝ ({0, tpbRho p₁, tpbRho p₂, tpbRho01 p₁, tpbRho01 p₂} : Set E)
  · rw [dite_eq_left hcol] at hout
    by_cases hsol : ∃ q : ℝ × ℝ × ℝ × ℝ × ℝ,
        SameDegSysK10 p₁ p₂ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧
        GridEqUpToSymm p₂ (reparamTPBAffine p₁ q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    · rw [dite_eq_left hsol] at hout
      by_cases hbox : max 0 (min hsol.choose.2.1 hsol.choose.2.2.1) ≤
            min 1 (max hsol.choose.2.1 hsol.choose.2.2.1) ∧
          max 0 (min hsol.choose.2.2.2.1 hsol.choose.2.2.2.2) ≤
            min 1 (max hsol.choose.2.2.2.1 hsol.choose.2.2.2.2)
      · rw [ite_eq_left hbox] at hout
        cases hout
        exact sameDegAlgSharedPatch_sound hsol.choose_spec.2 hbox.1 hbox.2
      · rw [ite_eq_right hbox] at hout
        cases hout
    · rw [dite_eq_right hsol] at hout
      cases hout
  · rw [dite_eq_right hcol] at hout
    cases hout

/-- When Algorithm 1 returns `.different` (for `1 ≤ n`, `1 ≤ m`), `HasAffineReparam p₁ p₂`
cannot hold. -/
theorem not_hasAffineReparam_of_sameDegAlgOutcome_different {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E}
    (hout : sameDegAlgOutcome p₁ p₂ = .different) :
    ¬ HasAffineReparam p₁ p₂ := by
  classical
  intro haff
  have hcol : Collinear ℝ ({0, tpbRho p₁, tpbRho p₂} : Set E) ∧
      Coplanar ℝ ({0, tpbRho p₁, tpbRho p₂, tpbRho10 p₁, tpbRho10 p₂} : Set E) ∧
      Coplanar ℝ ({0, tpbRho p₁, tpbRho p₂, tpbRho01 p₁, tpbRho01 p₂} : Set E) :=
    ⟨collinear_tpbRho_of_hasAffineReparam haff, coplanar_tpbRho10_of_hasAffineReparam haff,
      coplanar_tpbRho01_of_hasAffineReparam haff⟩
  rcases (hasAffineReparam_iff_exists_sameDegSysK10 hn hm p₁ p₂).mp haff
    with ⟨κ, a, b, c, d, hsys, hpoly⟩
  have hsol : ∃ q : ℝ × ℝ × ℝ × ℝ × ℝ,
      SameDegSysK10 p₁ p₂ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧
      GridEqUpToSymm p₂ (reparamTPBAffine p₁ q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
    ⟨(κ, a, b, c, d), hsys, hpoly ▸ gridEqUpToSymm_refl p₂⟩
  unfold sameDegAlgOutcome at hout
  dsimp only at hout
  rw [dite_eq_left hcol, dite_eq_left hsol] at hout
  by_cases hbox : max 0 (min hsol.choose.2.1 hsol.choose.2.2.1) ≤
        min 1 (max hsol.choose.2.1 hsol.choose.2.2.1) ∧
      max 0 (min hsol.choose.2.2.2.1 hsol.choose.2.2.2.2) ≤
        min 1 (max hsol.choose.2.2.2.1 hsol.choose.2.2.2.2)
  · rw [ite_eq_left hbox] at hout; cases hout
  · rw [ite_eq_right hbox] at hout; cases hout

end Theorem1AndAlgorithm1

end Papers.arxiv_2310_18337
