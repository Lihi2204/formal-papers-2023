module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. R. Kschischang, F. Manganiello, A.
   Ravagnani, K. Savary, "External Codes for Multiple Unicast Networks via Interference
   Alignment", arXiv:2309.04431 (v1), https://arxiv.org/abs/2309.04431. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Instances.RealVectorSpace
public import Papers.arxiv_2309_04431.AchievableRates

/-!
# Time Sharing and Convexity of the Achievable Rate Region

This module formalizes the second half of Section 3 (`\label{s:achievable}`, `FFAK.tex:667-732`)
of F. R. Kschischang, F. Manganiello, A. Ravagnani, and K. Savary, *External Codes for Multiple
Unicast Networks via Interference Alignment* (`arXiv:2309.04431v1`):

1. **Product of external codes over direct sums of `𝔽_q`-modules** (`LMUC.CodeOver.prod`,
   `LMUC.IsUnambiguous.prod`): given unambiguous codes `C₁` over `E₁` and `C₂` over `E₂`, their
   componentwise product is an unambiguous code over `E₁ × E₂` of cardinalities
   `|C_{1,i}| · |C_{2,i}|`.
2. **Proposition 18 (`\label{mixed}`, `FFAK.tex:673-697`)**
   (`LMUC.achievableRateRegionShot_timeSharing`,
   `LMUC.timeSharing_subset_achievableRateRegionShot`): for `m, m' ≥ 1`,
   `ℛ_{m + m'}(ℒ) ⊇ (m ℛ_m(ℒ) + m' ℛ_{m'}(ℒ)) / (m + m')`.
3. **Multi-round repetition and rational convex combinations**
   (`LMUC.achievableRateRegionShot_subset_mul`,
   `LMUC.achievableRateRegionShot_ratConvexComb`): `ℛ_m(ℒ) ⊆ ℛ_{k m}(ℒ)` for all `k ≥ 1`, and any
   rational convex combination of rates in `ℛ_{m₁}(ℒ)` and `ℛ_{m₂}(ℒ)` belongs to `ℛ_M(ℒ)` for a
   suitable multiple `M`.
4. **Theorem 19 (`FFAK.tex:703-731`)** (`LMUC.convex_achievableRateRegion`,
   `LMUC.convexHull_achievableRateRegionOne_subset`,
   `LMUC.convexHull_achievableRateRegionShot_subset`): the asymptotic achievable rate region
   `ℛ(ℒ)` is convex and therefore satisfies `conv(ℛ₁(ℒ)) ⊆ ℛ(ℒ)` (and `conv(ℛ_m(ℒ)) ⊆ ℛ(ℒ)` for
   every `m ≥ 1`).
-/

public section

namespace Papers.arxiv_2309_04431

open Matrix BigOperators
open scoped Papers.arxiv_2309_04431

/-! ### 1. Product of Codes Across Direct Sums of `𝔽_q`-Modules -/

/-- Coordinatewise equivalence `((α → E₁) × (α → E₂)) ≃ (α → E₁ × E₂)` sending `(u, v)` to
`fun a ↦ (u a, v a)`. -/
def piProdEquiv {E₁ E₂ : Type*} (α : Type*) : ((α → E₁) × (α → E₂)) ≃ (α → E₁ × E₂) where
  toFun p a := (p.1 a, p.2 a)
  invFun f := (fun a ↦ (f a).1, fun a ↦ (f a).2)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem piProdEquiv_apply {E₁ E₂ : Type*} (α : Type*) (p : (α → E₁) × (α → E₂)) (a : α) :
    piProdEquiv α p a = (p.1 a, p.2 a) := by
  rfl

@[simp]
theorem piProdEquiv_symm_apply {E₁ E₂ : Type*} (α : Type*) (f : α → E₁ × E₂) :
    (piProdEquiv α).symm f = (fun a ↦ (f a).1, fun a ↦ (f a).2) := by
  rfl

namespace LMUC

variable {Fq : Type*} (L : LMUC Fq)

section CodeProd

variable {E₁ E₂ : Type*}

/-- Coordinatewise product of a code `C₁ : L.CodeOver E₁` and a code `C₂ : L.CodeOver E₂`, giving
a code over the direct sum `E₁ × E₂` (`FFAK.tex:692`). -/
def CodeOver.prod (C₁ : L.CodeOver E₁) (C₂ : L.CodeOver E₂) : L.CodeOver (E₁ × E₂) :=
  fun i ↦ ((C₁ i).product (C₂ i)).map (piProdEquiv (Fin (L.s i))).toEmbedding

@[simp]
theorem CodeOver.card_prod (C₁ : L.CodeOver E₁) (C₂ : L.CodeOver E₂) (i : Fin L.n) :
    (CodeOver.prod L C₁ C₂ i).card = (C₁ i).card * (C₂ i).card := by
  simp [CodeOver.prod, Finset.card_product]

@[simp]
theorem CodeOver.nonempty_prod (C₁ : L.CodeOver E₁) (C₂ : L.CodeOver E₂) (i : Fin L.n) :
    (CodeOver.prod L C₁ C₂ i).Nonempty ↔ (C₁ i).Nonempty ∧ (C₂ i).Nonempty := by
  simp [CodeOver.prod, Finset.product_eq_sprod, Finset.nonempty_product]

@[simp]
theorem CodeOver.mem_prod_iff (C₁ : L.CodeOver E₁) (C₂ : L.CodeOver E₂) (i : Fin L.n)
    (w : Fin (L.s i) → E₁ × E₂) :
    w ∈ CodeOver.prod L C₁ C₂ i ↔
      (fun a ↦ (w a).1) ∈ C₁ i ∧ (fun a ↦ (w a).2) ∈ C₂ i := by
  simp [CodeOver.prod, Finset.product_eq_sprod]

variable [CommRing Fq] [AddCommGroup E₁] [Module Fq E₁] [AddCommGroup E₂] [Module Fq E₂]

/-- Componentwise linearity of `actMatrix` over `E₁ × E₂`. -/
theorem actMatrix_prod {A B : Type*} [Fintype A]
    (u : A → E₁) (v : A → E₂) (M : Matrix A B Fq) :
    actMatrix (fun a ↦ (u a, v a)) M = fun b ↦ (actMatrix u M b, actMatrix v M b) := by
  ext b
  · simp [actMatrix_apply, Prod.fst_sum]
  · simp [actMatrix_apply, Prod.snd_sum]

/-- Componentwise linearity of `L.channelOutput` over `E₁ × E₂`. -/
theorem channelOutput_prod
    (c₁ : ∀ j : Fin L.n, Fin (L.s j) → E₁)
    (c₂ : ∀ j : Fin L.n, Fin (L.s j) → E₂) (i : Fin L.n) :
    L.channelOutput (fun j a ↦ (c₁ j a, c₂ j a)) i =
      fun b ↦ (L.channelOutput c₁ i b, L.channelOutput c₂ i b) := by
  ext b
  · simp [L.channelOutput_eq_sum, actMatrix_apply, Prod.fst_sum]
  · simp [L.channelOutput_eq_sum, actMatrix_apply, Prod.snd_sum]

/-- Membership in `L.fanOutWord (CodeOver.prod L C₁ C₂)` splits componentwise into membership in
`L.fanOutWord C₁` and `L.fanOutWord C₂`. -/
theorem mem_fanOutWord_prod_iff [DecidableEq E₁] [DecidableEq E₂]
    (C₁ : L.CodeOver E₁) (C₂ : L.CodeOver E₂) (i : Fin L.n)
    (w : Fin (L.s i) → E₁ × E₂) (y : Fin (L.t i) → E₁ × E₂) :
    y ∈ L.fanOutWord (CodeOver.prod L C₁ C₂) i w ↔
      (fun b ↦ (y b).1) ∈ L.fanOutWord C₁ i (fun a ↦ (w a).1) ∧
        (fun b ↦ (y b).2) ∈ L.fanOutWord C₂ i (fun a ↦ (w a).2) := by
  simp only [L.mem_fanOutWord_iff, CodeOver.mem_prod_iff]
  constructor
  · rintro ⟨c, rfl, hcj, rfl⟩
    refine ⟨⟨fun j a ↦ (c j a).1, rfl, fun j hj ↦ (hcj j hj).1, ?_⟩,
      ⟨fun j a ↦ (c j a).2, rfl, fun j hj ↦ (hcj j hj).2, ?_⟩⟩
    · ext b
      have h := congrFun (L.channelOutput_prod (fun j a ↦ (c j a).1) (fun j a ↦ (c j a).2) i) b
      exact (congrArg Prod.fst h).symm
    · ext b
      have h := congrFun (L.channelOutput_prod (fun j a ↦ (c j a).1) (fun j a ↦ (c j a).2) i) b
      exact (congrArg Prod.snd h).symm
  · rintro ⟨⟨c₁, hc₁i, hc₁j, hc₁y⟩, ⟨c₂, hc₂i, hc₂j, hc₂y⟩⟩
    refine ⟨fun j a ↦ (c₁ j a, c₂ j a), ?_, fun j hj ↦ ⟨hc₁j j hj, hc₂j j hj⟩, ?_⟩
    · ext a
      · exact congrFun hc₁i a
      · exact congrFun hc₂i a
    · rw [L.channelOutput_prod]
      ext b
      · exact congrFun hc₁y b
      · exact congrFun hc₂y b

/-- If `C₁` and `C₂` are unambiguous codes for `L`, then their product `CodeOver.prod L C₁ C₂` is
unambiguous (`FFAK.tex:693-694`). -/
theorem IsUnambiguous.prod [DecidableEq E₁] [DecidableEq E₂]
    {C₁ : L.CodeOver E₁} {C₂ : L.CodeOver E₂}
    (hC₁ : L.IsUnambiguous C₁) (hC₂ : L.IsUnambiguous C₂) :
    L.IsUnambiguous (CodeOver.prod L C₁ C₂) := by
  rw [L.isUnambiguous_iff] at hC₁ hC₂ ⊢
  intro i w₁ w₂ hw₁ hw₂ hne
  rw [CodeOver.mem_prod_iff] at hw₁ hw₂
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [L.mem_fanOutWord_prod_iff] at hy₁ hy₂
  apply hne
  have h1 : (fun a ↦ (w₁ a).1) = (fun a ↦ (w₂ a).1) := by
    by_contra hne1
    exact Finset.disjoint_left.mp (hC₁ i hw₁.1 hw₂.1 hne1) hy₁.1 hy₂.1
  have h2 : (fun a ↦ (w₁ a).2) = (fun a ↦ (w₂ a).2) := by
    by_contra hne2
    exact Finset.disjoint_left.mp (hC₂ i hw₁.2 hw₂.2 hne2) hy₁.2 hy₂.2
  ext a
  · exact congrFun h1 a
  · exact congrFun h2 a

end CodeProd

end LMUC

/-! ### 2. `𝔽_q`-Linear Isomorphism `𝔽_{q^m} × 𝔽_{q^{m'}} ≃ₗ[𝔽_q] 𝔽_{q^{m + m'}}` -/

/-- For `m, m' ≥ 1`, the `𝔽_q`-dimensions of `extField Fq m × extField Fq m'` and
`extField Fq (m + m')` both equal `m + m'`. -/
theorem finrank_extField_prod_eq (Fq : Type*) [Field Fq] [Fintype Fq]
    {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') :
    Module.finrank Fq (extField Fq m × extField Fq m') =
      Module.finrank Fq (extField Fq (m + m')) := by
  have hmm' : 1 ≤ m + m' := by omega
  rw [Module.finrank_prod, finrank_extField Fq hm, finrank_extField Fq hm',
    finrank_extField Fq hmm']

/-- **Field-extension direct-sum isomorphism (`FFAK.tex:681-693`)**: For `m, m' ≥ 1`, an
`𝔽_q`-linear equivalence `(extField Fq m × extField Fq m') ≃ₗ[Fq] extField Fq (m + m')`
corresponding to `\varphi_{m + m'} ∘ (\varphi_m^{-1} × \varphi_{m'}^{-1})`. -/
noncomputable def extFieldProdEquiv (Fq : Type*) [Field Fq] [Fintype Fq]
    {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') :
    (extField Fq m × extField Fq m') ≃ₗ[Fq] extField Fq (m + m') :=
  LinearEquiv.ofFinrankEq (extField Fq m × extField Fq m') (extField Fq (m + m'))
    (finrank_extField_prod_eq Fq hm hm')

/-! ### 3. Proposition 18: Time-Sharing Inclusion for `m`-Shot Rate Regions -/

/-- Logarithmic base-change identity underlying Proposition 18 (`FFAK.tex:695`): for `q > 1`,
`m, m' ≥ 1`, and `u, u' > 0`,
`log_{q^{m + m'}}(u · u') = (m log_{q^m}(u) + m' log_{q^{m'}}(u')) / (m + m')`. -/
theorem logb_pow_add_mul {q u u' : ℝ} (hq : 1 < q) {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (hu : 0 < u) (hu' : 0 < u') :
    Real.logb (q ^ (m + m')) (u * u') =
      ((m : ℝ) * Real.logb (q ^ m) u + (m' : ℝ) * Real.logb (q ^ m') u') /
        ((m : ℝ) + (m' : ℝ)) := by
  have hlogq : Real.log q ≠ 0 := ne_of_gt (Real.log_pos hq)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm'0 : (m' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmm'0 : (m : ℝ) + (m' : ℝ) ≠ 0 := by positivity
  simp only [Real.logb, Real.log_pow, Nat.cast_add, Real.log_mul (ne_of_gt hu) (ne_of_gt hu')]
  field_simp

namespace LMUC

variable {Fq : Type*} [Field Fq] [Fintype Fq] (L : LMUC Fq)

/-- **Proposition 18 (`\label{mixed}`, `FFAK.tex:673-697`)**: Let `ℒ` be a `q`-LMUC and
`m, m' ≥ 1`. If `α ∈ ℛ_m(ℒ)` and `α' ∈ ℛ_{m'}(ℒ)`, then
`(m α + m' α') / (m + m') ∈ ℛ_{m + m'}(ℒ)`. -/
theorem achievableRateRegionShot_timeSharing {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    {α α' : Fin L.n → ℝ} (hα : α ∈ L.achievableRateRegionShot m)
    (hα' : α' ∈ L.achievableRateRegionShot m') :
    (fun i ↦ ((m : ℝ) * α i + (m' : ℝ) * α' i) / ((m : ℝ) + (m' : ℝ))) ∈
      L.achievableRateRegionShot (m + m') := by
  rw [L.mem_achievableRateRegionShot_iff] at hα hα' ⊢
  rcases hα with ⟨C, hC, hne, hα_eq⟩
  rcases hα' with ⟨C', hC', hne', hα'_eq⟩
  let φ := extFieldProdEquiv Fq hm hm'
  refine ⟨CodeOver.mapEquiv L φ (CodeOver.prod L C C'),
    (hC.prod L hC').mapEquiv L φ, ?_, ?_⟩
  · intro i
    rw [CodeOver.nonempty_mapEquiv, CodeOver.nonempty_prod]
    exact ⟨hne i, hne' i⟩
  · intro i
    rw [CodeOver.card_mapEquiv, CodeOver.card_prod, Nat.cast_mul, hα_eq i, hα'_eq i]
    have hq : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
    have hu : (0 : ℝ) < ((C i).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hne i))
    have hu' : (0 : ℝ) < ((C' i).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hne' i))
    exact (logb_pow_add_mul hq hm hm' hu hu').symm

/-- **Proposition 18 (`\label{mixed}`, set-inclusion form, `FFAK.tex:673-676`)**:
`{γ | ∃ α ∈ ℛ_m(ℒ), ∃ α' ∈ ℛ_{m'}(ℒ), γ = (m / (m + m')) • α + (m' / (m + m')) • α'} ⊆
ℛ_{m + m'}(ℒ)`. -/
theorem timeSharing_subset_achievableRateRegionShot {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') :
    {γ : Fin L.n → ℝ |
      ∃ α ∈ L.achievableRateRegionShot m,
        ∃ α' ∈ L.achievableRateRegionShot m',
          γ = ((m : ℝ) / ((m : ℝ) + (m' : ℝ))) • α +
            ((m' : ℝ) / ((m : ℝ) + (m' : ℝ))) • α'} ⊆
      L.achievableRateRegionShot (m + m') := by
  rintro γ ⟨α, hα, α', hα', rfl⟩
  have hmem := L.achievableRateRegionShot_timeSharing hm hm' hα hα'
  convert hmem using 1
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### 4. Multi-Round Repetition and Rational Convex Combinations -/

/-- Repeating an `m`-shot achievable rate `k ≥ 1` times preserves achievability:
`ℛ_m(ℒ) ⊆ ℛ_{k m}(ℒ)` (`FFAK.tex:725-730`). -/
theorem achievableRateRegionShot_subset_mul {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    L.achievableRateRegionShot m ⊆ L.achievableRateRegionShot (k * m) := by
  intro α hα
  have haux : ∀ d : ℕ, α ∈ L.achievableRateRegionShot ((d + 1) * m) := by
    intro d
    induction d with
    | zero =>
      simpa using hα
    | succ d ih =>
      have hdm : 1 ≤ (d + 1) * m := Nat.mul_pos (Nat.succ_pos d) hm
      have hts := L.achievableRateRegionShot_timeSharing hdm hm ih hα
      have heq : (d + 1) * m + m = (d + 1 + 1) * m := by ring
      rw [heq] at hts
      convert hts using 1
      ext i
      have hpos : (((d + 1) * m : ℕ) : ℝ) + (m : ℝ) ≠ 0 := by positivity
      field_simp
  have hk_eq : (k - 1 + 1) * m = k * m := by
    rw [Nat.sub_add_cancel hk]
  simpa [hk_eq] using haux (k - 1)

/-- Any positive rational convex combination `(a / (a + b)) • α + (b / (a + b)) • β` (with
`a, b ≥ 1`) of rates `α ∈ ℛ_{m₁}(ℒ)` and `β ∈ ℛ_{m₂}(ℒ)` is achievable in
`(a + b) (m₁ m₂)` shots (`FFAK.tex:725-730`). -/
theorem achievableRateRegionShot_ratConvexComb {m₁ m₂ a b : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {α β : Fin L.n → ℝ} (hα : α ∈ L.achievableRateRegionShot m₁)
    (hβ : β ∈ L.achievableRateRegionShot m₂) :
    (((a : ℝ) / ((a : ℝ) + (b : ℝ))) • α + ((b : ℝ) / ((a : ℝ) + (b : ℝ))) • β) ∈
      L.achievableRateRegionShot ((a + b) * (m₁ * m₂)) := by
  have hα_mul : α ∈ L.achievableRateRegionShot (a * (m₁ * m₂)) := by
    have heq : a * (m₁ * m₂) = (a * m₂) * m₁ := by ring
    rw [heq]
    exact L.achievableRateRegionShot_subset_mul hm₁ (Nat.mul_pos ha hm₂) hα
  have hβ_mul : β ∈ L.achievableRateRegionShot (b * (m₁ * m₂)) := by
    have heq : b * (m₁ * m₂) = (b * m₁) * m₂ := by ring
    rw [heq]
    exact L.achievableRateRegionShot_subset_mul hm₂ (Nat.mul_pos hb hm₁) hβ
  have haM : 1 ≤ a * (m₁ * m₂) := Nat.mul_pos ha (Nat.mul_pos hm₁ hm₂)
  have hbM : 1 ≤ b * (m₁ * m₂) := Nat.mul_pos hb (Nat.mul_pos hm₁ hm₂)
  have hts := L.achievableRateRegionShot_timeSharing haM hbM hα_mul hβ_mul
  have hshots : a * (m₁ * m₂) + b * (m₁ * m₂) = (a + b) * (m₁ * m₂) := by ring
  rw [hshots] at hts
  convert hts using 1
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  have hM : (m₁ : ℝ) * (m₂ : ℝ) ≠ 0 := by positivity
  have hab : (a : ℝ) + (b : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### 5. Theorem 19: Convexity of `ℛ(ℒ)` and `conv(ℛ₁(ℒ)) ⊆ ℛ(ℒ)` -/

/-- Every real number `t ∈ (0, 1)` can be approximated arbitrarily closely by rational weights of
the form `a / (a + b)` with positive integers `a, b ≥ 1`. -/
private theorem exists_pos_nat_ratio_approx {t ε : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hε : 0 < ε) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      dist ((a : ℝ) / ((a : ℝ) + (b : ℝ))) t < ε := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / t) (max (1 / (1 - t)) (1 / ε)))
  have hNt : 1 / t < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN1t : 1 / (1 - t) < (N : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNε : 1 / ε < (N : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos one_pos ht0) hNt
  have htN_gt : 1 < t * (N : ℝ) := by linarith [(div_lt_iff₀ ht0).mp hNt]
  have h1tN_gt : 1 < (1 - t) * (N : ℝ) := by linarith [(div_lt_iff₀ h1t).mp hN1t]
  have hinv_lt : 1 / (N : ℝ) < ε := (div_lt_iff₀ hN_pos).mpr
    (by linarith [(div_lt_iff₀ hε).mp hNε])
  let a : ℕ := ⌊t * (N : ℝ)⌋₊
  let b : ℕ := N - a
  have ha_le : (a : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (by positivity)
  have ha_lt : t * (N : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one (t * (N : ℝ))
  have ha1 : 1 ≤ a := by
    have : (1 : ℝ) < ((a + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have : 1 < a + 1 := by exact_mod_cast this
    omega
  have haN : a + 1 < N := by
    have : ((a + 1 : ℕ) : ℝ) < (N : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hb1 : 1 ≤ b := by omega
  have habN : (a : ℝ) + (b : ℝ) = (N : ℝ) := by
    exact_mod_cast (show a + b = N by omega)
  refine ⟨a, b, ha1, hb1, ?_⟩
  rw [habN, Real.dist_eq, abs_lt]
  have hdiv_le : (a : ℝ) / (N : ℝ) ≤ t := (div_le_iff₀ hN_pos).mpr ha_le
  have hdiv_gt : t - 1 / (N : ℝ) < (a : ℝ) / (N : ℝ) := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN_pos]
    exact ha_lt
  constructor <;> linarith

/-- **Theorem 19 (general convexity form, `FFAK.tex:703-731`)**: The asymptotic achievable rate
region `ℛ(ℒ) = cl(⋃_{m ≥ 1} ℛ_m(ℒ))` of any `q`-LMUC `ℒ` is convex in `ℝ^n`. -/
theorem convex_achievableRateRegion : Convex ℝ L.achievableRateRegion := by
  let S : Set (Fin L.n → ℝ) := ⋃ (m : ℕ) (_ : 1 ≤ m), L.achievableRateRegionShot m
  rw [L.achievableRateRegion_def]
  have hS_seg : ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • x + b • y ∈ closure S := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using subset_closure hy
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simpa using subset_closure hx
    have ha1 : a < 1 := by linarith
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    rcases Set.mem_iUnion₂.mp hx with ⟨m₁, hm₁, hx₁⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨m₂, hm₂, hy₂⟩
    let T : Set ℝ := {r | ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ r = (p : ℝ) / ((p : ℝ) + (q : ℝ))}
    let g : ℝ → (Fin L.n → ℝ) := fun r ↦ r • x + (1 - r) • y
    have hg_cont : Continuous g :=
      (continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)
    have hT_sub : T ⊆ g ⁻¹' closure S := by
      rintro r ⟨p, q, hp, hq, rfl⟩
      change g ((p : ℝ) / ((p : ℝ) + (q : ℝ))) ∈ closure S
      apply subset_closure
      refine Set.mem_iUnion₂.mpr ⟨(p + q) * (m₁ * m₂),
        Nat.mul_pos (by omega) (Nat.mul_pos hm₁ hm₂), ?_⟩
      have h1ml : 1 - (p : ℝ) / ((p : ℝ) + (q : ℝ)) = (q : ℝ) / ((p : ℝ) + (q : ℝ)) := by
        have hpq : (p : ℝ) + (q : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      dsimp only [g]
      rw [h1ml]
      exact L.achievableRateRegionShot_ratConvexComb hm₁ hm₂ hp hq hx₁ hy₂
    have ha_cl : a ∈ closure T := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨p, q, hp, hq, hdist⟩ := exists_pos_nat_ratio_approx ha_pos ha1 hε
      exact ⟨(p : ℝ) / ((p : ℝ) + (q : ℝ)), ⟨p, q, hp, hq, rfl⟩,
        by rwa [dist_comm]⟩
    exact closure_minimal hT_sub (isClosed_closure.preimage hg_cont) ha_cl
  intro x hx y hy a b ha hb hab
  have hstep1 : S ⊆ (fun x' : Fin L.n → ℝ ↦ a • x' + b • y) ⁻¹' closure S := by
    intro x' hx'
    have hcont_y : Continuous (fun y' : Fin L.n → ℝ ↦ a • x' + b • y') := by fun_prop
    exact closure_minimal (fun y' hy' ↦ hS_seg x' hx' y' hy' a b ha hb hab)
      (isClosed_closure.preimage hcont_y) hy
  have hcont_x : Continuous (fun x' : Fin L.n → ℝ ↦ a • x' + b • y) := by fun_prop
  exact closure_minimal hstep1 (isClosed_closure.preimage hcont_x) hx

/-- For every `m ≥ 1`, `conv(ℛ_m(ℒ)) ⊆ ℛ(ℒ)`. -/
theorem convexHull_achievableRateRegionShot_subset {m : ℕ} (hm : 1 ≤ m) :
    convexHull ℝ (L.achievableRateRegionShot m) ⊆ L.achievableRateRegion :=
  convexHull_min (L.achievableRateRegionShot_subset_achievableRateRegion hm)
    L.convex_achievableRateRegion

/-- **Theorem 19 (`FFAK.tex:703-707`)**: Let `ℒ` be a `q`-LMUC. Then
`conv(ℛ₁(ℒ)) ⊆ ℛ(ℒ)`. -/
theorem convexHull_achievableRateRegionOne_subset :
    convexHull ℝ (L.achievableRateRegionShot 1) ⊆ L.achievableRateRegion :=
  L.convexHull_achievableRateRegionShot_subset le_rfl

end LMUC

end Papers.arxiv_2309_04431
