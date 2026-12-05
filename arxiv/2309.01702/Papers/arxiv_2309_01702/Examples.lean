module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2309_01702.MomentDeriv
public import Papers.arxiv_2309_01702.MomentFunctions
public import Papers.arxiv_2309_01702.NewtonPolygon
public import Papers.arxiv_2309_01702.Polydisc
public import Papers.arxiv_2309_01702.RegularMoments
public import Papers.arxiv_2309_01702.SpacetimeDeriv

import Mathlib.Analysis.Complex.Basic

/-!
# Worked PDE Examples and Section 5 Errata Disproofs (`arXiv:2309.01702`)

Formalizes the concrete PDE examples in Section 5 (Examples 5.9, 5.10, 5.11 including regular
moment KdV and Burgers), the Section 6.3 Cauchy–Kovalevskaya comparison example `(EQExKC)`, and
the Section 5 source discrepancy disproofs (`L806`, `L982`) of Remy–Suwińska
(`arXiv:2309.01702v1`, `nonlinear_moment_PDE_V11.tex`), proved under standard Lean axioms.

## Main declarations

* **Example 5.9 (`\label{momentHE}`, `L790–849`)**: `semilinearHeatPDE`,
  `satisfiesAss1_semilinearHeatPDE`, `criticalValue_semilinearHeatPDE`,
  `momentNewtonPolygon_semilinearHeatPDE_of_forall_le`,
  `momentNewtonPolygon_semilinearHeatPDE_of_exists_lt`, and `L806` disproof
  `not_semilinearHeat_criticalValue_eq_max_index`.
* **Example 5.10 (`\label{momentBE}`, `L850–906`)**: `boussinesqPDE`,
  `satisfiesAss1_boussinesqPDE`, `boussinesq_nonleading_mem_quadrant`,
  `criticalValue_boussinesqPDE`, `momentNewtonPolygon_boussinesqPDE_of_le`,
  `momentNewtonPolygon_boussinesqPDE_of_lt`.
* **Example 5.11 (`\label{GeneralmomentBKVE}`, `L907–1000`)**: `grmBKdVPDE`,
  `satisfiesAss1_grmBKdVPDE`, `criticalValue_grmBKdVPDE`, `kdvPDE`, `satisfiesAss1_kdvPDE`,
  `criticalValue_kdvPDE`, `burgersPDE`, `satisfiesAss1_burgersPDE`, `criticalValue_burgersPDE`,
  and `L982` disproof `grmBKdV_literal_L982_contradicts_criticalValue`.
* **Section 6.3 (`\label{EQExKC}`, `L1447–1458`)**: `cauchyKovalevskayaExamplePDE`,
  `satisfiesAss1_cauchyKovalevskayaExamplePDE`, `criticalValue_cauchyKovalevskayaExamplePDE`,
  `isFormalSolution_cauchyKovalevskayaExamplePDE_iff`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2309_01702

/-! ### Common Helpers -/

section Helpers

private lemma evalTimeZero_one_ne_zero {N : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : ∀ d, 0 < ρ d) :
    evalTimeZero hρ₀ (1 : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) ≠ 0 := by
  intro h
  have hz := congrArg (fun f : HolomorphicPolydisc ρ ↦ HolomorphicOn.extend f 0) h
  rw [map_one, HolomorphicOn.extend_one (zero_mem_polydisc hρ), HolomorphicOn.extend_zero] at hz
  exact one_ne_zero hz

private lemma evalTimeZero_neg_one_ne_zero {N : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : ∀ d, 0 < ρ d) :
    evalTimeZero hρ₀ (-1 : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) ≠ 0 := by
  rw [map_neg, neg_ne_zero]; exact evalTimeZero_one_ne_zero hρ₀ hρ

private lemma evalTimeZero_ofNat_ne_zero {N : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : ∀ d, 0 < ρ d) (c : ℕ) [c.AtLeastTwo] :
    evalTimeZero hρ₀ (OfNat.ofNat c : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) ≠ 0 := by
  intro h
  have hz := congrArg (fun f : HolomorphicPolydisc ρ ↦ HolomorphicOn.extend f 0) h
  rw [map_ofNat, ← map_ofNat (algebraMap ℂ (HolomorphicPolydisc ρ)) c,
    HolomorphicOn.extend_algebraMap _ (zero_mem_polydisc hρ), HolomorphicOn.extend_zero,
    ← Nat.cast_ofNat] at hz
  exact Nat.cast_ne_zero.mpr (NeZero.ne c) hz

private lemma weightedOrder_fin1 {s₁ : ℝ} (q : Fin 1 → ℕ) :
    weightedOrder (fun _ : Fin 1 ↦ s₁) q = s₁ * (q 0 : ℝ) := by
  rw [weightedOrder_def, Fin.sum_univ_one]

/-- Shared 1D PDE monomial `t^v * c(t,x) * u^r * (∂_{m;x}^q u)^p` (`p ≥ 1`). -/
private noncomputable def mk1DTerm {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (κ : ℕ) (hκ : 0 < κ)
    (q p r v : ℕ) (hp : 1 ≤ p) (c : HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁)))
    (hc : evalTimeZero hρ₀ c ≠ 0) : MomentPdeTerm 1 κ ρ₀ (fun _ : Fin 1 ↦ ρ₁) :=
  if hq : q = 0 then
    { n := 1, hn := Nat.one_pos, i := fun _ ↦ 0, hi := fun _ ↦ hκ,
      q := fun _ _ ↦ 0, r := fun _ ↦ r + p, hr := fun _ ↦ by omega,
      hiq_inj := fun _ _ _ ↦ Subsingleton.elim _ _, v := v, coeff := c,
      coeff_t0_ne_zero := fun _ ↦ hc }
  else if hr : r = 0 then
    { n := 1, hn := Nat.one_pos, i := fun _ ↦ 0, hi := fun _ ↦ hκ,
      q := fun _ _ ↦ q, r := fun _ ↦ p, hr := fun _ ↦ hp,
      hiq_inj := fun _ _ _ ↦ Subsingleton.elim _ _, v := v, coeff := c,
      coeff_t0_ne_zero := fun _ ↦ hc }
  else
    { n := 2, hn := Nat.zero_lt_two, i := fun _ ↦ 0, hi := fun _ ↦ hκ,
      q := fun ℓ _ ↦ if ℓ = 0 then 0 else q, r := fun ℓ ↦ if ℓ = 0 then r else p,
      hr := fun ℓ ↦ by fin_cases ℓ <;> dsimp only <;> [exact Nat.pos_of_ne_zero hr; exact hp],
      hiq_inj := fun ℓ₁ ℓ₂ h ↦ by
        fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> try rfl
        · exact absurd (by simpa using (congrFun (congrArg Prod.snd h) 0).symm) hq
        · exact absurd (by simpa using congrFun (congrArg Prod.snd h) 0) hq,
      v := v, coeff := c, coeff_t0_ne_zero := fun _ ↦ hc }

private lemma mk1DTerm_mem_signature_iff {ρ₀ ρ₁ : ℝ} {hρ₀ : 0 < ρ₀} {κ : ℕ} {hκ : 0 < κ}
    {q p r v : ℕ} {hp : 1 ≤ p}
    {c : HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁))}
    {hc : evalTimeZero hρ₀ c ≠ 0} {i' : ℕ} {q' : Fin 1 → ℕ} {m' : ℕ} :
    ((i', q'), m') ∈ (mk1DTerm hρ₀ κ hκ q p r v hp c hc).signature ↔
      i' = 0 ∧ (if q = 0 then q' = (fun _ ↦ 0) ∧ m' = r + p
        else (q' = (fun _ ↦ q) ∧ m' = p) ∨ (r ≠ 0 ∧ q' = (fun _ ↦ 0) ∧ m' = r)) := by
  dsimp only [mk1DTerm]
  by_cases hq : q = 0
  · simp only [hq, ↓reduceDIte, ↓reduceIte, MomentPdeTerm.mem_signature_iff]
    simp [eq_comm, and_assoc]
  · simp only [hq, ↓reduceDIte, ↓reduceIte]
    by_cases hr : r = 0
    · simp only [hr, ↓reduceDIte, MomentPdeTerm.mem_signature_iff]
      simp [eq_comm, and_assoc]
    · simp only [hr, ↓reduceDIte, MomentPdeTerm.mem_signature_iff]
      constructor
      · rintro ⟨ℓ, h⟩; fin_cases ℓ <;> dsimp only at h <;> simp at h <;> tauto
      · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ <;> [exact ⟨1, by ext <;> simp⟩;
          exact ⟨0, by ext <;> simp⟩]

private lemma mk1DTerm_signature_inj {ρ₀ ρ₁ : ℝ} {hρ₀ : 0 < ρ₀} {κ : ℕ} {hκ : 0 < κ}
    {q₁ p₁ r₁ v₁ : ℕ} {hp₁ : 1 ≤ p₁}
    {c₁ : HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁))}
    {hc₁ : evalTimeZero hρ₀ c₁ ≠ 0}
    {q₂ p₂ r₂ v₂ : ℕ} {hp₂ : 1 ≤ p₂}
    {c₂ : HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁))}
    {hc₂ : evalTimeZero hρ₀ c₂ ≠ 0}
    (hp_or : (q₁ ≠ 0 ∧ q₂ ≠ 0) ∨ p₁ = p₂)
    (hsig : (mk1DTerm hρ₀ κ hκ q₁ p₁ r₁ v₁ hp₁ c₁ hc₁).signature =
      (mk1DTerm hρ₀ κ hκ q₂ p₂ r₂ v₂ hp₂ c₂ hc₂).signature) :
    q₁ = q₂ ∧ p₁ = p₂ ∧ r₁ = r₂ := by
  by_cases hq₁ : q₁ = 0 <;> by_cases hq₂ : q₂ = 0
  · rcases hp_or with ⟨h, _⟩ | rfl
    · exact absurd hq₁ h
    · have hm : ((0, fun _ ↦ 0), r₁ + p₁) ∈
          (mk1DTerm hρ₀ κ hκ q₁ p₁ r₁ v₁ hp₁ c₁ hc₁).signature :=
        mk1DTerm_mem_signature_iff.mpr ⟨rfl, by simp [hq₁]⟩
      rw [hsig, mk1DTerm_mem_signature_iff] at hm
      have hm' := hm.2; simp only [hq₂, ↓reduceIte] at hm'
      exact ⟨hq₁.trans hq₂.symm, rfl, by omega⟩
  · have hm : ((0, fun _ ↦ q₂), p₂) ∈ (mk1DTerm hρ₀ κ hκ q₂ p₂ r₂ v₂ hp₂ c₂ hc₂).signature :=
      mk1DTerm_mem_signature_iff.mpr ⟨rfl, by simp [hq₂]⟩
    rw [← hsig, mk1DTerm_mem_signature_iff] at hm
    have hm' := hm.2; simp only [hq₁, ↓reduceIte] at hm'
    exact absurd (congrFun hm'.1 0) hq₂
  · have hm : ((0, fun _ ↦ q₁), p₁) ∈ (mk1DTerm hρ₀ κ hκ q₁ p₁ r₁ v₁ hp₁ c₁ hc₁).signature :=
      mk1DTerm_mem_signature_iff.mpr ⟨rfl, by simp [hq₁]⟩
    rw [hsig, mk1DTerm_mem_signature_iff] at hm
    have hm' := hm.2; simp only [hq₂, ↓reduceIte] at hm'
    exact absurd (congrFun hm'.1 0) hq₁
  · have hm1 : ((0, fun _ ↦ q₁), p₁) ∈ (mk1DTerm hρ₀ κ hκ q₁ p₁ r₁ v₁ hp₁ c₁ hc₁).signature :=
      mk1DTerm_mem_signature_iff.mpr ⟨rfl, by simp [hq₁]⟩
    rw [hsig, mk1DTerm_mem_signature_iff] at hm1
    have hm1' := hm1.2; simp only [hq₂, ↓reduceIte] at hm1'
    rcases hm1' with ⟨hf, hp⟩ | ⟨_, hf, _⟩
    · refine ⟨congrFun hf 0, hp, ?_⟩
      by_cases hr₁ : r₁ = 0
      · by_cases hr₂ : r₂ = 0
        · omega
        · have hm : ((0, fun _ ↦ 0), r₂) ∈
              (mk1DTerm hρ₀ κ hκ q₂ p₂ r₂ v₂ hp₂ c₂ hc₂).signature :=
            mk1DTerm_mem_signature_iff.mpr ⟨rfl, by simp [hq₂, hr₂]⟩
          rw [← hsig, mk1DTerm_mem_signature_iff] at hm
          have hm' := hm.2; simp only [hq₁, ↓reduceIte] at hm'
          rcases hm' with ⟨hf0, _⟩ | ⟨hr, _⟩
          · exact absurd (congrFun hf0 0).symm hq₁
          · exact absurd hr₁ hr
      · have hm : ((0, fun _ ↦ 0), r₁) ∈
            (mk1DTerm hρ₀ κ hκ q₁ p₁ r₁ v₁ hp₁ c₁ hc₁).signature :=
          mk1DTerm_mem_signature_iff.mpr ⟨rfl, by simp [hq₁, hr₁]⟩
        rw [hsig, mk1DTerm_mem_signature_iff] at hm
        have hm' := hm.2; simp only [hq₂, ↓reduceIte] at hm'
        rcases hm' with ⟨hf0, _⟩ | ⟨_, _, hr⟩
        · exact absurd (congrFun hf0 0).symm hq₂
        · exact hr
    · exact absurd (congrFun hf 0) hq₁

private lemma mk1DTerm_vals {ρ₀ ρ₁ : ℝ} {hρ₀ : 0 < ρ₀} {κ : ℕ} {hκ : 0 < κ}
    (q p r v : ℕ) (hp : 1 ≤ p)
    (c : HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁)))
    (hc : evalTimeZero hρ₀ c ≠ 0) (s₁ : ℝ) :
    let t := mk1DTerm hρ₀ κ hκ q p r v hp c hc
    (∑ ℓ : Fin t.n, t.r ℓ * t.i ℓ = 0) ∧ t.v = v ∧ termY t = (v : ℝ) ∧
    (∀ s₀ : ℝ, (∑ ℓ : Fin t.n, (s₀ * (t.r ℓ : ℝ) * (t.i ℓ : ℝ) +
      (t.r ℓ : ℝ) * weightedOrder (fun _ : Fin 1 ↦ s₁) (t.q ℓ))) = ((p * q : ℕ) : ℝ) * s₁) := by
  intro t
  by_cases hq : q = 0
  · let t' : MomentPdeTerm 1 κ ρ₀ (fun _ : Fin 1 ↦ ρ₁) :=
      { n := 1, hn := Nat.one_pos, i := fun _ ↦ 0, hi := fun _ ↦ hκ,
        q := fun _ _ ↦ 0, r := fun _ ↦ r + p, hr := fun _ ↦ by omega,
        hiq_inj := fun _ _ _ ↦ Subsingleton.elim _ _, v := v, coeff := c,
        coeff_t0_ne_zero := fun _ ↦ hc }
    have ht : t = t' := by dsimp only [t, t', mk1DTerm]; simp only [hq, ↓reduceDIte]
    rw [ht]
    refine ⟨by simp [t'], rfl, by rw [termY_def]; simp [t'],
      fun s₀ ↦ by simp [t', hq, weightedOrder_fin1]⟩
  · by_cases hr : r = 0
    · let t' : MomentPdeTerm 1 κ ρ₀ (fun _ : Fin 1 ↦ ρ₁) :=
        { n := 1, hn := Nat.one_pos, i := fun _ ↦ 0, hi := fun _ ↦ hκ,
          q := fun _ _ ↦ q, r := fun _ ↦ p, hr := fun _ ↦ hp,
          hiq_inj := fun _ _ _ ↦ Subsingleton.elim _ _, v := v, coeff := c,
          coeff_t0_ne_zero := fun _ ↦ hc }
      have ht : t = t' := by dsimp only [t, t', mk1DTerm]; simp only [hq, hr, ↓reduceDIte]
      rw [ht]
      refine ⟨by simp [t'], rfl, by rw [termY_def]; simp [t'], fun s₀ ↦ by
        simp [t', weightedOrder_fin1]; ring⟩
    · let t' : MomentPdeTerm 1 κ ρ₀ (fun _ : Fin 1 ↦ ρ₁) :=
        { n := 2, hn := Nat.zero_lt_two, i := fun _ ↦ 0, hi := fun _ ↦ hκ,
          q := fun ℓ _ ↦ if ℓ = 0 then 0 else q, r := fun ℓ ↦ if ℓ = 0 then r else p,
          hr := fun ℓ ↦ by fin_cases ℓ <;> dsimp only <;> [exact Nat.pos_of_ne_zero hr; exact hp],
          hiq_inj := fun ℓ₁ ℓ₂ h ↦ by
            fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> try rfl
            · exact absurd (by simpa using (congrFun (congrArg Prod.snd h) 0).symm) hq
            · exact absurd (by simpa using congrFun (congrArg Prod.snd h) 0) hq,
          v := v, coeff := c, coeff_t0_ne_zero := fun _ ↦ hc }
      have ht : t = t' := by dsimp only [t, t', mk1DTerm]; simp only [hq, hr, ↓reduceDIte]
      rw [ht]
      refine ⟨by simp [t'], rfl, by rw [termY_def]; simp [t'], fun s₀ ↦ by
        simp [t', Fin.sum_univ_two, weightedOrder_fin1]; ring⟩

end Helpers

/-! ### Example 5.9 (`\label{momentHE}`, `L790–849`): Semilinear Regular Moment Heat Equation -/

section SemilinearHeat

section SemilinearHeatParams

variable {N : ℕ} [NeZero N] {s₀ : ℝ} (hs₀ : 0 < s₀) {m₀ : ℂ → ℂ}
  (hm₀ : IsRegularMomentFunction s₀ m₀) {s : Fin N → ℝ} (hs : ∀ d, 1 ≤ s d)
  {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
  {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
  (r : ℕ) (hr : 2 ≤ r) (v v_b : ℕ)
  (a b_tilde : HolomorphicPolydisc (Fin.cons ρ₀ ρ))
  (ha : evalTimeZero hρ₀ a ≠ 0) (hb : evalTimeZero hρ₀ b_tilde ≠ 0)

/-- The semilinear regular moment heat equation
`∂_{m₀;t} u - t^v a(t,x) Δ_{m;x} u + t^{v_b} b̃(t,x) u^r = f̃(t,x)` written in canonical
nonlinear moment PDE form with `κ = 1` and `N + 1` monomial terms. -/
@[expose] noncomputable def semilinearHeatPDE : NonlinearMomentPDE N :=
  let spaceTerm (d : Fin N) : MomentPdeTerm N 1 ρ₀ ρ :=
    { n := 1, hn := Nat.one_pos, i := fun _ ↦ 0, hi := fun _ ↦ Nat.one_pos,
      q := fun _ ↦ Pi.single d 2, r := fun _ ↦ 1, hr := fun _ ↦ le_rfl,
      hiq_inj := fun _ _ _ ↦ Subsingleton.elim _ _, v := v, coeff := a,
      coeff_t0_ne_zero := fun _ ↦ ha }
  let nonlinTerm : MomentPdeTerm N 1 ρ₀ ρ :=
    { n := 1, hn := Nat.one_pos, i := fun _ ↦ 0, hi := fun _ ↦ Nat.one_pos,
      q := fun _ ↦ 0, r := fun _ ↦ r, hr := fun _ ↦ by omega,
      hiq_inj := fun _ _ _ ↦ Subsingleton.elim _ _, v := v_b, coeff := -b_tilde,
      coeff_t0_ne_zero := fun _ ↦ by rw [map_neg, neg_ne_zero]; exact hb }
  { s₀ := s₀, hs₀ := hs₀, m₀ := m₀, hm₀ := hm₀, s := s, hs := hs, m := m, hm := hm,
    ρ₀ := ρ₀, hρ₀ := hρ₀, ρ := ρ, hρ := hρ, κ := 1, hκ := le_rfl,
    numTerms := N + 1, hnumTerms := Nat.succ_pos N,
    terms := fun k ↦ if hk : (k : ℕ) < N then spaceTerm ⟨k.1, hk⟩ else nonlinTerm,
    terms_inj := by
      intro k₁ k₂ hsig; dsimp only at hsig
      have hmem : ∀ (k : Fin (N + 1)) (d : Fin N),
          ((0, Pi.single d 2), 1) ∈
            (if hk : (k : ℕ) < N then spaceTerm ⟨k.1, hk⟩ else nonlinTerm).signature ↔
            ∃ hk : (k : ℕ) < N, (⟨k.1, hk⟩ : Fin N) = d := by
        intro k d; split_ifs with hk <;> rw [MomentPdeTerm.mem_signature_iff]
        · constructor
          · rintro ⟨_, h⟩
            have h2 := congrFun (congrArg (fun p ↦ p.1.2) h) d
            dsimp only [spaceTerm] at h2; rw [Pi.single_eq_same] at h2
            refine ⟨hk, Fin.ext ?_⟩; by_contra hne
            have hne' : (⟨k.1, hk⟩ : Fin N) ≠ d := fun e ↦ hne (congrArg Fin.val e)
            rw [Pi.single_eq_of_ne hne'.symm] at h2; omega
          · rintro ⟨_, rfl⟩; exact ⟨0, rfl⟩
        · constructor
          · rintro ⟨_, h⟩; dsimp only [nonlinTerm] at h
            have h2 := congrFun (congrArg (fun p ↦ p.1.2) h) d
            dsimp only at h2; simp only [Pi.zero_apply, Pi.single_eq_same] at h2; omega
          · rintro ⟨h', _⟩; exact absurd h' hk
      by_cases h₁ : (k₁ : ℕ) < N
      · have hm := (hmem k₁ ⟨k₁.1, h₁⟩).mpr ⟨h₁, rfl⟩; rw [hsig] at hm
        obtain ⟨_, h⟩ := (hmem k₂ ⟨k₁.1, h₁⟩).mp hm
        exact Fin.ext (congrArg Fin.val h).symm
      · by_cases h₂ : (k₂ : ℕ) < N
        · have hm := (hmem k₂ ⟨k₂.1, h₂⟩).mpr ⟨h₂, rfl⟩; rw [← hsig] at hm
          obtain ⟨h₁', _⟩ := (hmem k₁ ⟨k₂.1, h₂⟩).mp hm; exact absurd h₁' h₁
        · exact Fin.ext (by omega) }

@[simp] theorem semilinearHeatPDE_s₀ :
    (semilinearHeatPDE hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb).s₀ = s₀ := rfl

@[simp] theorem semilinearHeatPDE_s :
    (semilinearHeatPDE hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb).s = s := rfl

@[simp] theorem semilinearHeatPDE_κ :
    (semilinearHeatPDE hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb).κ = 1 := rfl

@[simp] theorem semilinearHeatPDE_numTerms :
    (semilinearHeatPDE hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb).numTerms = N + 1 := rfl

private lemma semilinearHeatPDE_term_vals
    (k : Fin (semilinearHeatPDE hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb).numTerms) :
    let eq := semilinearHeatPDE hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb
    (∑ ℓ : Fin (eq.terms k).n, (eq.terms k).r ℓ * (eq.terms k).i ℓ = 0) ∧
    (∀ hk : (k : ℕ) < N, termX eq k = 2 * s ⟨k.1, hk⟩ ∧ termY (eq.terms k) = (v : ℝ)) ∧
    (¬ (k : ℕ) < N → termX eq k = 0 ∧ termY (eq.terms k) = (v_b : ℝ)) := by
  classical
  intro eq
  by_cases hk : (k : ℕ) < N
  · let t' : MomentPdeTerm N eq.κ eq.ρ₀ eq.ρ :=
      { n := 1, hn := Nat.one_pos, i := fun _ ↦ 0, hi := fun _ ↦ Nat.one_pos,
        q := fun _ ↦ Pi.single ⟨k.1, hk⟩ 2, r := fun _ ↦ 1, hr := fun _ ↦ le_rfl,
        hiq_inj := fun _ _ _ ↦ Subsingleton.elim _ _, v := v, coeff := a,
        coeff_t0_ne_zero := fun _ ↦ ha }
    have ht : eq.terms k = t' := by
      change (if hk' : (k : ℕ) < N then _ else _) = t'
      simp only [hk, ↓reduceDIte]; rfl
    refine ⟨by rw [ht]; simp [t'], fun _ ↦ ⟨?_, ?_⟩, fun hnot ↦ absurd hk hnot⟩
    · rw [termX_def, ht, semilinearHeatPDE_s, Fin.sum_univ_one, weightedOrder_def]
      simp only [t', Nat.cast_one, Nat.cast_zero, mul_zero, zero_add, one_mul]
      rw [Finset.sum_eq_single ⟨k.1, hk⟩ (fun i _ hi ↦ by simp [hi])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [Pi.single_eq_same, Nat.cast_ofNat]; ring
    · rw [termY_def, ht]; simp [t']
  · have hbn : evalTimeZero hρ₀ (-b_tilde) ≠ 0 := by rw [map_neg, neg_ne_zero]; exact hb
    let t' : MomentPdeTerm N eq.κ eq.ρ₀ eq.ρ :=
      { n := 1, hn := Nat.one_pos, i := fun _ ↦ 0, hi := fun _ ↦ Nat.one_pos,
        q := fun _ ↦ 0, r := fun _ ↦ r, hr := fun _ ↦ by omega,
        hiq_inj := fun _ _ _ ↦ Subsingleton.elim _ _, v := v_b, coeff := -b_tilde,
        coeff_t0_ne_zero := fun _ ↦ hbn }
    have ht : eq.terms k = t' := by
      change (if hk' : (k : ℕ) < N then _ else _) = t'
      simp only [hk, ↓reduceDIte]; rfl
    refine ⟨by rw [ht]; simp [t'], fun hk' ↦ absurd hk' hk, fun _ ↦ ⟨?_, ?_⟩⟩
    · rw [termX_def, ht, Fin.sum_univ_one, weightedOrder_def]; simp [t']
    · rw [termY_def, ht]; simp [t']

private lemma semilinearHeatPDE_slopeTerms_empty (hle : ∀ d : Fin N, 2 * s d ≤ s₀) :
    slopeTerms (semilinearHeatPDE hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb) = ∅ := by
  let eq := semilinearHeatPDE hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb
  have hvals := semilinearHeatPDE_term_vals hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk; rw [mem_slopeTerms_iff, semilinearHeatPDE_s₀, semilinearHeatPDE_κ,
    Nat.cast_one, mul_one] at hk
  by_cases hkn : (k : ℕ) < N
  · rw [(hvals k).2.1 hkn |>.1] at hk; linarith [hle ⟨k.1, hkn⟩]
  · rw [(hvals k).2.2 hkn |>.1] at hk; linarith

/-- Assumption `ASS1` holds for `semilinearHeatPDE`. -/
theorem satisfiesAss1_semilinearHeatPDE :
    SatisfiesAss1 (semilinearHeatPDE hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb) := by
  rw [satisfiesAss1_def]; intro k
  have hk := (semilinearHeatPDE_term_vals hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb k).1
  have hκ : (semilinearHeatPDE hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb).κ = 1 := rfl
  omega

/-- Critical value formula for `semilinearHeatPDE`, maximized over spatial orders
`s : Fin N → ℝ`. -/
theorem criticalValue_semilinearHeatPDE :
    criticalValue (semilinearHeatPDE hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb) =
      if ∃ d : Fin N, s₀ < 2 * s d then
        (2 * Finset.univ.sup' Finset.univ_nonempty s - s₀) / (1 + (v : ℝ))
      else 0 := by
  let eq := semilinearHeatPDE hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb
  have hvals := semilinearHeatPDE_term_vals hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb
  have hκR : (eq.κ : ℝ) = 1 := by rw [semilinearHeatPDE_κ]; norm_num
  by_cases hex : ∃ d : Fin N, s₀ < 2 * s d
  · simp only [hex, ↓reduceIte]
    obtain ⟨d₀, hd₀⟩ := hex
    obtain ⟨dMax, _, hdMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty s
    set sMax : ℝ := Finset.univ.sup' Finset.univ_nonempty s
    have hd₀_le : s d₀ ≤ sMax := Finset.le_sup' s (Finset.mem_univ d₀)
    let kMax : Fin eq.numTerms := ⟨dMax.1, by rw [semilinearHeatPDE_numTerms]; omega⟩
    have hkMax_vals := (hvals kMax).2.1 dMax.isLt
    have hkMax_d : (⟨kMax.1, dMax.isLt⟩ : Fin N) = dMax := Fin.ext rfl
    rw [hkMax_d] at hkMax_vals
    have hkMax : kMax ∈ slopeTerms eq := by
      rw [mem_slopeTerms_iff, semilinearHeatPDE_s₀, hκR, hkMax_vals.1, ← hdMax]; linarith
    have hS : (slopeTerms eq).Nonempty := ⟨kMax, hkMax⟩
    have hv_pos : (0 : ℝ) < 1 + (v : ℝ) := by positivity
    have hmin_le : minSlope eq hS ≤ (1 + (v : ℝ)) / (2 * sMax - s₀) := by
      refine (minSlope_le eq hS hkMax).trans_eq ?_
      rw [edgeSlope_def, semilinearHeatPDE_s₀, hκR, hkMax_vals.1, hkMax_vals.2, ← hdMax, mul_one]
    have hle_min : (1 + (v : ℝ)) / (2 * sMax - s₀) ≤ minSlope eq hS := by
      obtain ⟨k_star, hk_mem, hmin_eq⟩ := exists_mem_slopeTerms_eq_minSlope eq hS
      rw [hmin_eq, edgeSlope_def, semilinearHeatPDE_s₀, hκR, mul_one]
      have hk_gt := (mem_slopeTerms_iff eq k_star).mp hk_mem
      rw [semilinearHeatPDE_s₀, hκR, mul_one] at hk_gt
      by_cases hk : (k_star : ℕ) < N
      · have hk_vals := (hvals k_star).2.1 hk
        rw [hk_vals.1] at hk_gt ⊢
        rw [hk_vals.2]
        have hd_le : s ⟨k_star.1, hk⟩ ≤ sMax := Finset.le_sup' s (Finset.mem_univ _)
        exact div_le_div_of_nonneg_left hv_pos.le (sub_pos.mpr hk_gt) (by linarith)
      · rw [(hvals k_star).2.2 hk |>.1] at hk_gt; linarith
    rw [criticalValue_of_nonempty eq hS, le_antisymm hmin_le hle_min, inv_div]
  · simp only [hex, ↓reduceIte]
    exact criticalValue_of_empty eq
      (semilinearHeatPDE_slopeTerms_empty hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb
        fun d ↦ not_lt.mp fun h ↦ hex ⟨d, h⟩)

/-- When `2 * s d ≤ s₀` for all `d`, the moment Newton polygon of `semilinearHeatPDE` collapses to
the quadrant `C(s₀, -1)`. -/
theorem momentNewtonPolygon_semilinearHeatPDE_of_forall_le (hle : ∀ d : Fin N, 2 * s d ≤ s₀) :
    momentNewtonPolygon (semilinearHeatPDE hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb) =
      quadrant s₀ (-1) := by
  simpa using momentNewtonPolygon_eq_quadrant_of_empty _
    (semilinearHeatPDE_slopeTerms_empty hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb hle)

/-- When `s₀ < 2 * s d` for some `d`, `slopeTerms` is nonempty and the moment Newton polygon of
`semilinearHeatPDE` equals `convexHull ℝ (C(s₀, -1) ∪ C(2 * sup_d s_d, v))`. -/
theorem momentNewtonPolygon_semilinearHeatPDE_of_exists_lt (hex : ∃ d : Fin N, s₀ < 2 * s d) :
    let eq := semilinearHeatPDE hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb
    (slopeTerms eq).Nonempty ∧
      momentNewtonPolygon eq =
        convexHull ℝ
          (quadrant s₀ (-1) ∪ quadrant (2 * Finset.univ.sup' Finset.univ_nonempty s) v) := by
  intro eq
  obtain ⟨d₀, hd₀⟩ := hex
  obtain ⟨dMax, _, hdMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty s
  set sMax : ℝ := Finset.univ.sup' Finset.univ_nonempty s
  have hvals := semilinearHeatPDE_term_vals hs₀ hm₀ hs hm hρ₀ hρ r hr v v_b a b_tilde ha hb
  have hκR : (eq.κ : ℝ) = 1 := by rw [semilinearHeatPDE_κ]; norm_num
  let k₀ : Fin eq.numTerms := ⟨d₀.1, by rw [semilinearHeatPDE_numTerms]; omega⟩
  have hk₀_d : (⟨k₀.1, d₀.isLt⟩ : Fin N) = d₀ := Fin.ext rfl
  have hS_ne : (slopeTerms eq).Nonempty := by
    refine ⟨k₀, ?_⟩
    rw [mem_slopeTerms_iff, semilinearHeatPDE_s₀, hκR, (hvals k₀).2.1 d₀.isLt |>.1, hk₀_d]
    linarith
  refine ⟨hS_ne, Subset.antisymm ?_ ?_⟩
  · rw [momentNewtonPolygon_def, semilinearHeatPDE_s₀, hκR, mul_one]
    refine convexHull_min (Set.union_subset ?_ (Set.iUnion_subset fun k ↦ ?_))
      (convex_convexHull ℝ _)
    · exact fun _ hp ↦ subset_convexHull ℝ _ (Set.mem_union_left _ hp)
    · by_cases hkn : (k : ℕ) < N
      · have hk_vals := (hvals k).2.1 hkn; rw [hk_vals.1, hk_vals.2]
        have hd_le : s ⟨k.1, hkn⟩ ≤ sMax := Finset.le_sup' s (Finset.mem_univ _)
        exact (quadrant_subset_quadrant (by linarith) le_rfl).trans
          (fun _ hp ↦ subset_convexHull ℝ _ (Set.mem_union_right _ hp))
      · have hk_vals := (hvals k).2.2 hkn; rw [hk_vals.1, hk_vals.2]
        exact (quadrant_subset_quadrant hs₀.le (by linarith [Nat.cast_nonneg (α := ℝ) v_b])).trans
          (fun _ hp ↦ subset_convexHull ℝ _ (Set.mem_union_left _ hp))
  · refine convexHull_min (Set.union_subset ?_ ?_) (convex_momentNewtonPolygon eq)
    · simpa [eq] using quadrant_subset_momentNewtonPolygon eq
    · let kMax : Fin eq.numTerms := ⟨dMax.1, by rw [semilinearHeatPDE_numTerms]; omega⟩
      have hk_vals := (hvals kMax).2.1 dMax.isLt
      have hkMax_d : (⟨kMax.1, dMax.isLt⟩ : Fin N) = dMax := Fin.ext rfl
      have hsub := term_quadrant_subset_momentNewtonPolygon eq kMax
      rwa [hk_vals.1, hk_vals.2, hkMax_d, ← hdMax] at hsub

end SemilinearHeatParams

/-- Concrete 2D instance of `semilinearHeatPDE` with `s₀ = 1`, `s = ![3, 2]`, `v = 0`, `r = 2`,
witnessing the coordinate-index maximum discrepancy for the semilinear heat critical value. -/
noncomputable def semilinearHeatMaxIndexPDE : NonlinearMomentPDE 2 :=
  semilinearHeatPDE (s := ![3, 2])
    (m := ![gammaMomentFunction 3, gammaMomentFunction 2]) (ρ := ![1, 1])
    zero_lt_one (isRegularMomentFunction_gamma zero_lt_one)
    (fun d ↦ by fin_cases d <;> norm_num)
    (fun d ↦ by fin_cases d <;> exact isRegularMomentFunction_gamma (by norm_num))
    zero_lt_one (fun d ↦ by fin_cases d <;> norm_num) 2 le_rfl 0 0 1 1
    (evalTimeZero_one_ne_zero zero_lt_one (fun d ↦ by fin_cases d <;> norm_num))
    (evalTimeZero_one_ne_zero zero_lt_one (fun d ↦ by fin_cases d <;> norm_num))

/-- Erratum disproof for the semilinear heat critical-value index formula: defining
`d* = max {d ∈ {1, …, N} | 2 s_d > s₀}` picks the largest coordinate index rather than an index
maximizing `s_d`. For `N = 2`, `s₀ = 1`, `s = ![3, 2]`, `v = 0`, we get `d* = 1` (`s 1 = 2`) and
`(2 * s d* - s₀) / (1 + v) = 3 ≠ 5`, whereas `criticalValue semilinearHeatMaxIndexPDE = 5`. -/
theorem not_semilinearHeat_criticalValue_eq_max_index :
    let s : Fin 2 → ℝ := ![3, 2]
    let S : Finset (Fin 2) := Finset.univ.filter fun d ↦ (1 : ℝ) < 2 * s d
    ∃ hS : S.Nonempty,
      S.max' hS = 1 ∧
      criticalValue semilinearHeatMaxIndexPDE = 5 ∧
      (2 * s (S.max' hS) - 1) / (1 + (0 : ℝ)) = 3 ∧
      (2 * s (S.max' hS) - 1) / (1 + (0 : ℝ)) ≠ criticalValue semilinearHeatMaxIndexPDE := by
  intro s S
  have hS : S.Nonempty := ⟨1, by simp [S, s]; norm_num⟩
  have hmax : S.max' hS = 1 := le_antisymm (Finset.max'_le S _ _ fun d _ ↦ Fin.le_last d)
    (Finset.le_max' S 1 (by simp [S, s]; norm_num))
  have hcv : criticalValue semilinearHeatMaxIndexPDE = 5 := by
    rw [semilinearHeatMaxIndexPDE, criticalValue_semilinearHeatPDE]
    have hex : ∃ d : Fin 2, (1 : ℝ) < 2 * (![3, 2] : Fin 2 → ℝ) d := ⟨0, by norm_num⟩
    have hsup : Finset.univ.sup' Finset.univ_nonempty (![3, 2] : Fin 2 → ℝ) = 3 :=
      le_antisymm (Finset.sup'_le _ _ fun d _ ↦ by fin_cases d <;> norm_num)
        (Finset.le_sup' (![3, 2] : Fin 2 → ℝ) (Finset.mem_univ 0))
    simp only [hex, ↓reduceIte, hsup]; norm_num
  have hval : (2 * s (S.max' hS) - 1) / (1 + (0 : ℝ)) = 3 := by rw [hmax]; norm_num [s]
  refine ⟨hS, hmax, hcv, hval, ?_⟩
  rw [hval, hcv]; norm_num

end SemilinearHeat

/-! ### Example 5.10 (`\label{momentBE}`, `L850–906`): Generalized Regular Moment Boussinesq -/

section Boussinesq

section BoussinesqParams

variable {s₀ : ℝ} (hs₀ : 0 < s₀) {m₀ : ℂ → ℂ} (hm₀ : IsRegularMomentFunction s₀ m₀)
  {s₁ : ℝ} (hs₁ : 1 ≤ s₁) {m₁ : ℂ → ℂ} (hm₁ : IsRegularMomentFunction s₁ m₁)
  {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁)
  (a : HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁))) (ha : evalTimeZero hρ₀ a ≠ 0)
  (S_P S_Q : Finset ℕ) (v_P v_Q : ℕ → ℕ)
  (c_P c_Q : ℕ → HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁)))
  (hc_P : ∀ r ∈ S_P, evalTimeZero hρ₀ (c_P r) ≠ 0)
  (hc_Q : ∀ r ∈ S_Q, evalTimeZero hρ₀ (c_Q r) ≠ 0)

/-- The generalized regular moment Boussinesq equation
`∂_{m₀;t}^2 u - a ∂_{m;x}^4 u - P(t,x,u) ∂_{m;x}^2 u - Q(t,x,u) (∂_{m;x} u)^2 = f̃`, where `P`
and `Q` are polynomials in `u` indexed by finite exponent sets `S_P, S_Q : Finset ℕ`. -/
noncomputable def boussinesqPDE : NonlinearMomentPDE 1 :=
  let eP := S_P.orderIsoOfFin rfl
  let eQ := S_Q.orderIsoOfFin rfl
  let qFn (k : Fin ((S_P.card + S_Q.card) + 1)) : ℕ :=
    if (k : ℕ) = 0 then 4 else if (k : ℕ) - 1 < S_P.card then 2 else 1
  let pFn (k : Fin ((S_P.card + S_Q.card) + 1)) : ℕ :=
    if (k : ℕ) = 0 then 1 else if (k : ℕ) - 1 < S_P.card then 1 else 2
  let rFn (k : Fin ((S_P.card + S_Q.card) + 1)) : ℕ :=
    if h0 : (k : ℕ) = 0 then 0
    else if h1 : (k : ℕ) - 1 < S_P.card then (eP ⟨k.1 - 1, h1⟩).1
    else (eQ ⟨k.1 - 1 - S_P.card, by omega⟩).1
  let vFn (k : Fin ((S_P.card + S_Q.card) + 1)) : ℕ :=
    if (k : ℕ) = 0 then 0 else if (k : ℕ) - 1 < S_P.card then v_P (rFn k) else v_Q (rFn k)
  let cFn (k : Fin ((S_P.card + S_Q.card) + 1)) :
      HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁)) :=
    if (k : ℕ) = 0 then a else if (k : ℕ) - 1 < S_P.card then c_P (rFn k) else c_Q (rFn k)
  { s₀ := s₀, hs₀ := hs₀, m₀ := m₀, hm₀ := hm₀, s := fun _ ↦ s₁, hs := fun _ ↦ hs₁,
    m := fun _ ↦ m₁, hm := fun _ ↦ hm₁, ρ₀ := ρ₀, hρ₀ := hρ₀, ρ := fun _ ↦ ρ₁, hρ := fun _ ↦ hρ₁,
    κ := 2, hκ := by omega, numTerms := (S_P.card + S_Q.card) + 1, hnumTerms := Nat.succ_pos _,
    terms := fun k ↦ mk1DTerm hρ₀ 2 Nat.zero_lt_two (qFn k) (pFn k) (rFn k) (vFn k)
      (by dsimp only [pFn]; split_ifs <;> omega) (cFn k) (by
        dsimp only [cFn, rFn]; split_ifs with h0 h1
        · exact ha
        · exact hc_P _ (eP ⟨k.1 - 1, h1⟩).2
        · exact hc_Q _ (eQ ⟨k.1 - 1 - S_P.card, by omega⟩).2),
    terms_inj := by
      intro k₁ k₂ hsig; dsimp only at hsig
      have hq₁ : qFn k₁ ≠ 0 := by dsimp only [qFn]; split_ifs <;> omega
      have hq₂ : qFn k₂ ≠ 0 := by dsimp only [qFn]; split_ifs <;> omega
      obtain ⟨hq, _, hr⟩ := mk1DTerm_signature_inj (Or.inl ⟨hq₁, hq₂⟩) hsig
      dsimp only [qFn, rFn] at hq hr
      by_cases h0₁ : (k₁ : ℕ) = 0 <;> by_cases h0₂ : (k₂ : ℕ) = 0
      · exact Fin.ext (by omega)
      · split_ifs at hq <;> omega
      · split_ifs at hq <;> omega
      · by_cases h1₁ : (k₁ : ℕ) - 1 < S_P.card <;> by_cases h1₂ : (k₂ : ℕ) - 1 < S_P.card
        · simp only [h0₁, h0₂, h1₁, h1₂, ↓reduceDIte] at hr
          have hidx := congrArg Fin.val (eP.injective (Subtype.ext hr))
          dsimp only at hidx; exact Fin.ext (by omega)
        · simp only [h0₁, h0₂, h1₁, h1₂, ↓reduceIte] at hq; omega
        · simp only [h0₁, h0₂, h1₁, h1₂, ↓reduceIte] at hq; omega
        · simp only [h0₁, h0₂, h1₁, h1₂, ↓reduceDIte] at hr
          have hidx := congrArg Fin.val (eQ.injective (Subtype.ext hr))
          dsimp only at hidx; exact Fin.ext (by omega) }

@[simp] theorem boussinesqPDE_s₀ :
    (boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q).s₀ = s₀ := by
  rw [boussinesqPDE]

@[simp] theorem boussinesqPDE_s :
    (boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q).s =
      fun _ ↦ s₁ := by
  rw [boussinesqPDE]

@[simp] theorem boussinesqPDE_κ :
    (boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q).κ = 2 := by
  rw [boussinesqPDE]

@[simp] theorem boussinesqPDE_numTerms :
    (boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q).numTerms =
      (S_P.card + S_Q.card) + 1 := by
  rw [boussinesqPDE]

private lemma boussinesq_term_vals
    (k : Fin
      (boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q).numTerms) :
    let eq := boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q
    (∑ ℓ : Fin (eq.terms k).n, (eq.terms k).r ℓ * (eq.terms k).i ℓ = 0) ∧
    ((k : ℕ) = 0 → termX eq k = 4 * s₁ ∧ termY (eq.terms k) = 0) ∧
    ((k : ℕ) ≠ 0 → termX eq k = 2 * s₁ ∧ 0 ≤ termY (eq.terms k)) := by
  intro eq
  have hk_lt : (k : ℕ) < (S_P.card + S_Q.card) + 1 :=
    lt_of_lt_of_eq k.isLt
      (boussinesqPDE_numTerms hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q)
  let rVal : ℕ :=
    if h0 : (k : ℕ) = 0 then 0
    else if h1 : (k : ℕ) - 1 < S_P.card then ((S_P.orderIsoOfFin rfl) ⟨k.1 - 1, h1⟩).1
    else ((S_Q.orderIsoOfFin rfl) ⟨k.1 - 1 - S_P.card, by omega⟩).1
  let vVal : ℕ :=
    if (k : ℕ) = 0 then 0 else if (k : ℕ) - 1 < S_P.card then v_P rVal else v_Q rVal
  let cVal : HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁)) :=
    if (k : ℕ) = 0 then a else if (k : ℕ) - 1 < S_P.card then c_P rVal else c_Q rVal
  have hcVal : evalTimeZero hρ₀ cVal ≠ 0 := by
    dsimp only [cVal, rVal]; split_ifs with h0 h1
    · exact ha
    · exact hc_P _ (S_P.orderIsoOfFin rfl ⟨k.1 - 1, h1⟩).2
    · exact hc_Q _ (S_Q.orderIsoOfFin rfl ⟨k.1 - 1 - S_P.card, by omega⟩).2
  have h1 := mk1DTerm_vals (hρ₀ := hρ₀) (κ := 2) (hκ := Nat.zero_lt_two)
    (if (k : ℕ) = 0 then 4 else if (k : ℕ) - 1 < S_P.card then 2 else 1)
    (if (k : ℕ) = 0 then 1 else if (k : ℕ) - 1 < S_P.card then 1 else 2)
    rVal vVal (by split_ifs <;> omega) cVal hcVal s₁
  rcases h1 with ⟨hi0, _, hy, hx⟩
  have hi0' : ∑ ℓ : Fin (eq.terms k).n, (eq.terms k).r ℓ * (eq.terms k).i ℓ = 0 := hi0
  have hy' : termY (eq.terms k) = (vVal : ℝ) := hy
  have hx' : termX eq k =
      (((if (k : ℕ) = 0 then 1 else if (k : ℕ) - 1 < S_P.card then 1 else 2) *
        (if (k : ℕ) = 0 then 4 else if (k : ℕ) - 1 < S_P.card then 2 else 1) : ℕ) : ℝ) * s₁ := by
    rw [termX_def]; exact hx s₀
  refine ⟨hi0', fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [hy']
    simp only [h0, ↓reduceIte, one_mul, Nat.cast_ofNat, vVal, Nat.cast_zero] at hx' ⊢
    exact ⟨hx', trivial⟩
  · refine ⟨?_, by rw [hy']; exact Nat.cast_nonneg _⟩
    rw [hx']; simp only [h0, ↓reduceIte]; split_ifs <;> norm_num

private lemma boussinesq_slopeTerms_empty (hle : 2 * s₁ ≤ s₀) :
    slopeTerms (boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q
      hc_P hc_Q) = ∅ := by
  let eq := boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q
  have hvals := boussinesq_term_vals hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q
    hc_P hc_Q
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk; rw [mem_slopeTerms_iff, boussinesqPDE_s₀, boussinesqPDE_κ] at hk
  norm_num at hk
  rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
  · linarith [(hvals k).2.1 hk0 |>.1]
  · linarith [(hvals k).2.2 hk0 |>.1]

/-- Assumption `ASS1` holds for `boussinesqPDE`. -/
theorem satisfiesAss1_boussinesqPDE :
    SatisfiesAss1
      (boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q) := by
  rw [satisfiesAss1_def]; intro k
  have hk := (boussinesq_term_vals hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q
    hc_P hc_Q k).1
  have hκ :
      (boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q).κ = 2 :=
    boussinesqPDE_κ hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q
  omega

/-- Every non-leading term point `(termX, termY)` of `boussinesqPDE` belongs to the quadrant
`C(4 s₁, 0)`. -/
theorem boussinesq_nonleading_mem_quadrant
    (k : Fin
      (boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q).numTerms)
    (hk : (k : ℕ) ≠ 0) :
    let eq := boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q
    (termX eq k, termY (eq.terms k)) ∈ quadrant (4 * s₁) 0 := by
  have hval := (boussinesq_term_vals hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q
    hc_P hc_Q k).2.2 hk
  rw [mem_quadrant_iff]; exact ⟨by linarith [hval.1], hval.2⟩

/-- Critical value of `boussinesqPDE`: `0` if `2 * s₁ ≤ s₀`, and `2 * s₁ - s₀` otherwise. -/
theorem criticalValue_boussinesqPDE :
    criticalValue (boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q) =
      if 2 * s₁ ≤ s₀ then 0 else 2 * s₁ - s₀ := by
  let eq := boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q
  have hvals := boussinesq_term_vals hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q
    hc_P hc_Q
  have hκR : (eq.κ : ℝ) = 2 := by rw [boussinesqPDE_κ]; norm_num
  by_cases hle : 2 * s₁ ≤ s₀
  · simp only [hle, ↓reduceIte]
    exact criticalValue_of_empty eq
      (boussinesq_slopeTerms_empty hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q
        hc_P hc_Q hle)
  · simp only [hle, ↓reduceIte]
    have hlt : s₀ < 2 * s₁ := not_le.mp hle
    let k0 : Fin eq.numTerms := ⟨0, eq.hnumTerms⟩
    have h0_vals := (hvals k0).2.1 rfl
    have hk0_mem : k0 ∈ slopeTerms eq := by
      rw [mem_slopeTerms_iff, boussinesqPDE_s₀, hκR]; linarith [h0_vals.1]
    have hS : (slopeTerms eq).Nonempty := ⟨k0, hk0_mem⟩
    have hedge0 : edgeSlope eq k0 = 1 / (2 * s₁ - s₀) := by
      rw [edgeSlope_def, boussinesqPDE_s₀, hκR, h0_vals.1, h0_vals.2, add_zero,
        show 4 * s₁ - s₀ * 2 = 2 * (2 * s₁ - s₀) by ring, div_mul_eq_div_div,
        div_self two_ne_zero]
    have hmin_le : minSlope eq hS ≤ 1 / (2 * s₁ - s₀) :=
      (minSlope_le eq hS hk0_mem).trans_eq hedge0
    have hle_min : 1 / (2 * s₁ - s₀) ≤ minSlope eq hS := by
      obtain ⟨k_star, hk_mem, hmin_eq⟩ := exists_mem_slopeTerms_eq_minSlope eq hS
      rw [hmin_eq]
      rcases eq_or_ne (k_star : ℕ) 0 with hk0 | hk_ne
      · have hkeq : k_star = k0 := Fin.ext hk0
        rw [hkeq]; exact hedge0.ge
      · have hkv := (hvals k_star).2.2 hk_ne
        have hk_gt := (mem_slopeTerms_iff eq k_star).mp hk_mem
        rw [boussinesqPDE_s₀, hκR, hkv.1] at hk_gt
        rw [edgeSlope_def, boussinesqPDE_s₀, hκR, hkv.1]
        have hden_pos : 0 < 2 * s₁ - s₀ * 2 := sub_pos.mpr hk_gt
        have hne : 2 * s₁ - s₀ ≠ 0 := (sub_pos.mpr hlt).ne'
        calc 1 / (2 * s₁ - s₀) = 2 / (2 * (2 * s₁ - s₀)) := by field_simp [hne]
          _ ≤ 2 / (2 * s₁ - s₀ * 2) :=
              div_le_div_of_nonneg_left zero_le_two hden_pos (by linarith)
          _ ≤ (2 + termY (eq.terms k_star)) / (2 * s₁ - s₀ * 2) :=
              div_le_div_of_nonneg_right (by linarith [hkv.2]) hden_pos.le
    rw [criticalValue_of_nonempty eq hS, le_antisymm hmin_le hle_min, one_div, inv_inv]

/-- When `2 * s₁ ≤ s₀`, the moment Newton polygon of `boussinesqPDE` collapses to `C(2 s₀, -2)`. -/
theorem momentNewtonPolygon_boussinesqPDE_of_le (hle : 2 * s₁ ≤ s₀) :
    momentNewtonPolygon
        (boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q) =
      quadrant (2 * s₀) (-2) := by
  simpa [mul_comm s₀ 2] using momentNewtonPolygon_eq_quadrant_of_empty _
    (boussinesq_slopeTerms_empty hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q
      hc_P hc_Q hle)

/-- When `s₀ < 2 * s₁`, `slopeTerms` is nonempty and the moment Newton polygon of `boussinesqPDE`
equals `convexHull ℝ (C(2 s₀, -2) ∪ C(4 s₁, 0))`. -/
theorem momentNewtonPolygon_boussinesqPDE_of_lt (hlt : s₀ < 2 * s₁) :
    let eq := boussinesqPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q
    (slopeTerms eq).Nonempty ∧
      momentNewtonPolygon eq = convexHull ℝ (quadrant (2 * s₀) (-2) ∪ quadrant (4 * s₁) 0) := by
  intro eq
  let k0 : Fin eq.numTerms := ⟨0, eq.hnumTerms⟩
  have hκR : (eq.κ : ℝ) = 2 := by rw [boussinesqPDE_κ]; norm_num
  have h0 := (boussinesq_term_vals hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha S_P S_Q v_P v_Q c_P c_Q
    hc_P hc_Q k0).2.1 rfl
  have hS_ne : (slopeTerms eq).Nonempty := by
    refine ⟨k0, ?_⟩
    rw [mem_slopeTerms_iff, boussinesqPDE_s₀, hκR]; linarith [h0.1]
  refine ⟨hS_ne, Subset.antisymm ?_ ?_⟩
  · rw [momentNewtonPolygon_def, boussinesqPDE_s₀, hκR]
    refine convexHull_min (Set.union_subset ?_ (Set.iUnion_subset fun k ↦ ?_))
      (convex_convexHull ℝ _)
    · rw [mul_comm s₀ 2]
      exact fun _ hp ↦ subset_convexHull ℝ _ (Set.mem_union_left _ hp)
    · rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
      · have hkeq : k = k0 := Fin.ext hk0
        rw [hkeq, h0.1, h0.2]; exact fun _ hp ↦ subset_convexHull ℝ _ (Set.mem_union_right _ hp)
      · have hk_mem := boussinesq_nonleading_mem_quadrant hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ a ha
          S_P S_Q v_P v_Q c_P c_Q hc_P hc_Q k hk0
        rw [mem_quadrant_iff] at hk_mem
        exact (quadrant_subset_quadrant hk_mem.1 hk_mem.2).trans
          (fun _ hp ↦ subset_convexHull ℝ _ (Set.mem_union_right _ hp))
  · refine convexHull_min (Set.union_subset ?_ ?_) (convex_momentNewtonPolygon eq)
    · simpa [eq, mul_comm s₀ 2] using quadrant_subset_momentNewtonPolygon eq
    · have hsub := term_quadrant_subset_momentNewtonPolygon eq k0; rwa [h0.1, h0.2] at hsub

end BoussinesqParams

end Boussinesq

/-! ### Example 5.11 (`\label{GeneralmomentBKVE}`, `L907–1000`): grmBKdV, KdV & Burgers -/

section GrmBKdV

section GrmBKdVParams

variable {s₀ : ℝ} (hs₀ : 0 < s₀) {m₀ : ℂ → ℂ} (hm₀ : IsRegularMomentFunction s₀ m₀)
  {s₁ : ℝ} (hs₁ : 1 ≤ s₁) {m₁ : ℂ → ℂ} (hm₁ : IsRegularMomentFunction s₁ m₁)
  {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁)
  (q₁ q₂ : ℕ) (S₁ S₂ : Finset ℕ) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
  (hdisj : q₁ = q₂ → Disjoint S₁ S₂) (v₁Fun v₂Fun : ℕ → ℕ)
  (c₁ c₂ : ℕ → HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁)))
  (hc₁ : ∀ r ∈ S₁, evalTimeZero hρ₀ (c₁ r) ≠ 0)
  (hc₂ : ∀ r ∈ S₂, evalTimeZero hρ₀ (c₂ r) ≠ 0)

/-- The generalized regular moment Burgers–Korteweg–de Vries equation
`∂_{m₀;t} u - P_{q₁}(t,x,u) ∂_{m;x}^{q₁} u - P_{q₂}(t,x,u) ∂_{m;x}^{q₂} u = f̃(t,x)` with
nonempty exponent supports `S₁, S₂ : Finset ℕ`. -/
noncomputable def grmBKdVPDE : NonlinearMomentPDE 1 :=
  let e₁ := S₁.orderIsoOfFin rfl
  let e₂ := S₂.orderIsoOfFin rfl
  let qFn (k : Fin (S₁.card + S₂.card)) : ℕ := if (k : ℕ) < S₁.card then q₁ else q₂
  let rFn (k : Fin (S₁.card + S₂.card)) : ℕ :=
    if hk : (k : ℕ) < S₁.card then (e₁ ⟨k.1, hk⟩).1 else (e₂ ⟨k.1 - S₁.card, by omega⟩).1
  let vFn (k : Fin (S₁.card + S₂.card)) : ℕ :=
    if (k : ℕ) < S₁.card then v₁Fun (rFn k) else v₂Fun (rFn k)
  let cFn (k : Fin (S₁.card + S₂.card)) :
      HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁)) :=
    if (k : ℕ) < S₁.card then c₁ (rFn k) else c₂ (rFn k)
  { s₀ := s₀, hs₀ := hs₀, m₀ := m₀, hm₀ := hm₀, s := fun _ ↦ s₁, hs := fun _ ↦ hs₁,
    m := fun _ ↦ m₁, hm := fun _ ↦ hm₁, ρ₀ := ρ₀, hρ₀ := hρ₀, ρ := fun _ ↦ ρ₁, hρ := fun _ ↦ hρ₁,
    κ := 1, hκ := le_rfl, numTerms := S₁.card + S₂.card,
    hnumTerms := add_pos hS₁.card_pos hS₂.card_pos,
    terms := fun k ↦ mk1DTerm hρ₀ 1 Nat.one_pos (qFn k) 1 (rFn k) (vFn k) le_rfl (cFn k) (by
      dsimp only [cFn, rFn]; split_ifs with hk
      · exact hc₁ _ (e₁ ⟨k.1, hk⟩).2
      · exact hc₂ _ (e₂ ⟨k.1 - S₁.card, by omega⟩).2),
    terms_inj := by
      intro k₁ k₂ hsig; dsimp only at hsig
      obtain ⟨hq, _, hr⟩ := mk1DTerm_signature_inj (Or.inr rfl) hsig
      dsimp only [qFn, rFn] at hq hr
      by_cases hk₁ : (k₁ : ℕ) < S₁.card <;> by_cases hk₂ : (k₂ : ℕ) < S₁.card
      · simp only [hk₁, hk₂, ↓reduceDIte] at hr
        have hidx := congrArg Fin.val (e₁.injective (Subtype.ext hr))
        dsimp only at hidx; exact Fin.ext hidx
      · simp only [hk₁, hk₂, ↓reduceIte] at hq
        simp only [hk₁, hk₂, ↓reduceDIte] at hr
        exact absurd (hr ▸ (e₂ ⟨k₂.1 - S₁.card, by omega⟩).2)
          (Finset.disjoint_left.mp (hdisj hq) (e₁ ⟨k₁.1, hk₁⟩).2)
      · simp only [hk₁, hk₂, ↓reduceIte] at hq
        simp only [hk₁, hk₂, ↓reduceDIte] at hr
        exact absurd (hr.symm ▸ (e₂ ⟨k₁.1 - S₁.card, by omega⟩).2)
          (Finset.disjoint_left.mp (hdisj hq.symm) (e₁ ⟨k₂.1, hk₂⟩).2)
      · simp only [hk₁, hk₂, ↓reduceDIte] at hr
        have hnot1 := not_lt.mp hk₁; have hnot2 := not_lt.mp hk₂
        have hidx := congrArg Fin.val (e₂.injective (Subtype.ext hr))
        dsimp only at hidx; exact Fin.ext (by omega) }

@[simp] theorem grmBKdVPDE_s₀ :
    (grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj v₁Fun v₂Fun c₁ c₂
      hc₁ hc₂).s₀ = s₀ := by
  rw [grmBKdVPDE]

@[simp] theorem grmBKdVPDE_s :
    (grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj v₁Fun v₂Fun c₁ c₂
      hc₁ hc₂).s = fun _ ↦ s₁ := by
  rw [grmBKdVPDE]

@[simp] theorem grmBKdVPDE_κ :
    (grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj v₁Fun v₂Fun c₁ c₂
      hc₁ hc₂).κ = 1 := by
  rw [grmBKdVPDE]

@[simp] theorem grmBKdVPDE_numTerms :
    (grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj v₁Fun v₂Fun c₁ c₂
      hc₁ hc₂).numTerms = S₁.card + S₂.card := by
  rw [grmBKdVPDE]

private lemma grmBKdVPDE_term_cases
    (k : Fin (grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj v₁Fun v₂Fun c₁ c₂
      hc₁ hc₂).numTerms) :
    let eq := grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj v₁Fun v₂Fun c₁ c₂
      hc₁ hc₂
    (∑ ℓ : Fin (eq.terms k).n, (eq.terms k).r ℓ * (eq.terms k).i ℓ = 0) ∧
      ((termX eq k = (q₁ : ℝ) * s₁ ∧ S₁.inf' hS₁ v₁Fun ≤ (eq.terms k).v ∧
          termY (eq.terms k) = ((eq.terms k).v : ℝ)) ∨
        (termX eq k = (q₂ : ℝ) * s₁ ∧ S₂.inf' hS₂ v₂Fun ≤ (eq.terms k).v ∧
          termY (eq.terms k) = ((eq.terms k).v : ℝ))) := by
  intro eq
  have hk_lt : (k : ℕ) < S₁.card + S₂.card :=
    lt_of_lt_of_eq k.isLt
      (grmBKdVPDE_numTerms hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj
        v₁Fun v₂Fun c₁ c₂ hc₁ hc₂)
  let rVal : ℕ :=
    if hk : (k : ℕ) < S₁.card then ((S₁.orderIsoOfFin rfl) ⟨k.1, hk⟩).1
    else ((S₂.orderIsoOfFin rfl) ⟨k.1 - S₁.card, by omega⟩).1
  let vVal : ℕ := if (k : ℕ) < S₁.card then v₁Fun rVal else v₂Fun rVal
  let cVal : HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁)) :=
    if (k : ℕ) < S₁.card then c₁ rVal else c₂ rVal
  have hcVal : evalTimeZero hρ₀ cVal ≠ 0 := by
    dsimp only [cVal, rVal]; split_ifs with hk
    · exact hc₁ _ (S₁.orderIsoOfFin rfl ⟨k.1, hk⟩).2
    · exact hc₂ _ (S₂.orderIsoOfFin rfl ⟨k.1 - S₁.card, by omega⟩).2
  have h1 := mk1DTerm_vals (hρ₀ := hρ₀) (κ := 1) (hκ := Nat.one_pos)
    (if (k : ℕ) < S₁.card then q₁ else q₂) 1 rVal vVal le_rfl cVal hcVal s₁
  rcases h1 with ⟨hi0, hv, hy, hx⟩
  have hi0' : ∑ ℓ : Fin (eq.terms k).n, (eq.terms k).r ℓ * (eq.terms k).i ℓ = 0 := hi0
  have hv' : (eq.terms k).v = vVal := hv
  have hy' : termY (eq.terms k) = (vVal : ℝ) := hy
  have hxt0 : termX eq k = ((1 * (if (k : ℕ) < S₁.card then q₁ else q₂) : ℕ) : ℝ) * s₁ := by
    rw [termX_def]; exact hx s₀
  have hxt : termX eq k = ((if (k : ℕ) < S₁.card then q₁ else q₂ : ℕ) : ℝ) * s₁ := by
    simpa [one_mul] using hxt0
  refine ⟨hi0', ?_⟩
  by_cases hk : (k : ℕ) < S₁.card
  · simp only [hk, ↓reduceIte] at hxt
    refine Or.inl ⟨hxt, ?_, by rw [hy', hv']⟩
    rw [hv']; dsimp only [vVal, rVal]; simp only [hk, ↓reduceIte, ↓reduceDIte]
    exact Finset.inf'_le v₁Fun (S₁.orderIsoOfFin rfl ⟨k.1, hk⟩).2
  · simp only [hk, ↓reduceIte] at hxt
    refine Or.inr ⟨hxt, ?_, by rw [hy', hv']⟩
    rw [hv']; dsimp only [vVal, rVal]; simp only [hk, ↓reduceIte, ↓reduceDIte]
    exact Finset.inf'_le v₂Fun (S₂.orderIsoOfFin rfl ⟨k.1 - S₁.card, by omega⟩).2

private lemma grmBKdVPDE_exists_mins :
    let eq := grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj v₁Fun v₂Fun c₁ c₂
      hc₁ hc₂
    (∃ k₁ : Fin eq.numTerms, termX eq k₁ = (q₁ : ℝ) * s₁ ∧
      termY (eq.terms k₁) = ((S₁.inf' hS₁ v₁Fun : ℕ) : ℝ)) ∧
    (∃ k₂ : Fin eq.numTerms, termX eq k₂ = (q₂ : ℝ) * s₁ ∧
      termY (eq.terms k₂) = ((S₂.inf' hS₂ v₂Fun : ℕ) : ℝ)) := by
  intro eq
  have hnum : eq.numTerms = S₁.card + S₂.card :=
    grmBKdVPDE_numTerms hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj v₁Fun v₂Fun c₁ c₂ hc₁ hc₂
  have hv_eq : ∀ k : Fin eq.numTerms, (eq.terms k).v =
      if hk : (k : ℕ) < S₁.card then v₁Fun ((S₁.orderIsoOfFin rfl ⟨k.1, hk⟩).1)
      else v₂Fun ((S₂.orderIsoOfFin rfl ⟨k.1 - S₁.card, by
        have := lt_of_lt_of_eq k.isLt hnum; omega⟩).1) := fun k ↦ by
    have hk_lt : (k : ℕ) < S₁.card + S₂.card := lt_of_lt_of_eq k.isLt hnum
    let rVal : ℕ :=
      if hk : (k : ℕ) < S₁.card then ((S₁.orderIsoOfFin rfl) ⟨k.1, hk⟩).1
      else ((S₂.orderIsoOfFin rfl) ⟨k.1 - S₁.card, by omega⟩).1
    let vVal : ℕ := if (k : ℕ) < S₁.card then v₁Fun rVal else v₂Fun rVal
    let cVal : HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁)) :=
      if (k : ℕ) < S₁.card then c₁ rVal else c₂ rVal
    have hcVal : evalTimeZero hρ₀ cVal ≠ 0 := by
      dsimp only [cVal, rVal]; split_ifs with hk
      · exact hc₁ _ (S₁.orderIsoOfFin rfl ⟨k.1, hk⟩).2
      · exact hc₂ _ (S₂.orderIsoOfFin rfl ⟨k.1 - S₁.card, by omega⟩).2
    have hv : (eq.terms k).v = vVal := (mk1DTerm_vals (hρ₀ := hρ₀) (κ := 1) (hκ := Nat.one_pos)
      (if (k : ℕ) < S₁.card then q₁ else q₂) 1 rVal vVal le_rfl cVal hcVal s₁).2.1
    rw [hv]; dsimp only [vVal, rVal]; split_ifs <;> rfl
  have hx_eq : ∀ k : Fin eq.numTerms, termX eq k =
      ((if (k : ℕ) < S₁.card then q₁ else q₂ : ℕ) : ℝ) * s₁ := fun k ↦ by
    have hk_lt : (k : ℕ) < S₁.card + S₂.card := lt_of_lt_of_eq k.isLt hnum
    let rVal : ℕ :=
      if hk : (k : ℕ) < S₁.card then ((S₁.orderIsoOfFin rfl) ⟨k.1, hk⟩).1
      else ((S₂.orderIsoOfFin rfl) ⟨k.1 - S₁.card, by omega⟩).1
    let vVal : ℕ := if (k : ℕ) < S₁.card then v₁Fun rVal else v₂Fun rVal
    let cVal : HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁)) :=
      if (k : ℕ) < S₁.card then c₁ rVal else c₂ rVal
    have hcVal : evalTimeZero hρ₀ cVal ≠ 0 := by
      dsimp only [cVal, rVal]; split_ifs with hk
      · exact hc₁ _ (S₁.orderIsoOfFin rfl ⟨k.1, hk⟩).2
      · exact hc₂ _ (S₂.orderIsoOfFin rfl ⟨k.1 - S₁.card, by omega⟩).2
    have hx0 : termX eq k = ((1 * (if (k : ℕ) < S₁.card then q₁ else q₂) : ℕ) : ℝ) * s₁ := by
      rw [termX_def]
      exact (mk1DTerm_vals (hρ₀ := hρ₀) (κ := 1) (hκ := Nat.one_pos)
        (if (k : ℕ) < S₁.card then q₁ else q₂) 1 rVal vVal le_rfl cVal hcVal s₁).2.2.2 s₀
    simpa [one_mul] using hx0
  have hcases := grmBKdVPDE_term_cases hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj
    v₁Fun v₂Fun c₁ c₂ hc₁ hc₂
  refine ⟨?_, ?_⟩
  · obtain ⟨r₁, hr₁, hinf₁⟩ := Finset.exists_mem_eq_inf' hS₁ v₁Fun
    obtain ⟨k₁, hk₁⟩ := (S₁.orderIsoOfFin rfl).surjective ⟨r₁, hr₁⟩
    let k : Fin eq.numTerms := ⟨k₁.1, by rw [hnum]; omega⟩
    have hx : termX eq k = (q₁ : ℝ) * s₁ := by
      rw [hx_eq k]; simp only [k, k₁.isLt, ↓reduceIte]
    have hv : (eq.terms k).v = S₁.inf' hS₁ v₁Fun := by
      rw [hv_eq k]; simp only [k, k₁.isLt, ↓reduceDIte]
      have hval : ((S₁.orderIsoOfFin rfl) ⟨k₁.1, k₁.isLt⟩).1 = r₁ := congrArg Subtype.val hk₁
      rw [hval, ← hinf₁]
    have hy : termY (eq.terms k) = ((eq.terms k).v : ℝ) := by
      rcases (hcases k).2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
    exact ⟨k, hx, hy.trans (congrArg (Nat.cast (R := ℝ)) hv)⟩
  · obtain ⟨r₂, hr₂, hinf₂⟩ := Finset.exists_mem_eq_inf' hS₂ v₂Fun
    obtain ⟨k₂, hk₂⟩ := (S₂.orderIsoOfFin rfl).surjective ⟨r₂, hr₂⟩
    let k : Fin eq.numTerms := ⟨S₁.card + k₂.1, by rw [hnum]; omega⟩
    have hnot : ¬ (k : ℕ) < S₁.card := by dsimp only [k]; omega
    have hx : termX eq k = (q₂ : ℝ) * s₁ := by
      rw [hx_eq k]; simp only [hnot, ↓reduceIte]
    have hv : (eq.terms k).v = S₂.inf' hS₂ v₂Fun := by
      rw [hv_eq k]; simp only [hnot, ↓reduceDIte]
      have hk_sub : (⟨(S₁.card + k₂.1) - S₁.card, by omega⟩ : Fin S₂.card) = k₂ := by ext; simp
      have hval : ((S₂.orderIsoOfFin rfl) ⟨(S₁.card + k₂.1) - S₁.card, by omega⟩).1 = r₂ := by
        rw [hk_sub]; exact congrArg Subtype.val hk₂
      rw [hval, ← hinf₂]
    have hy : termY (eq.terms k) = ((eq.terms k).v : ℝ) := by
      rcases (hcases k).2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
    exact ⟨k, hx, hy.trans (congrArg (Nat.cast (R := ℝ)) hv)⟩

/-- Assumption `ASS1` holds for `grmBKdVPDE`. -/
theorem satisfiesAss1_grmBKdVPDE :
    SatisfiesAss1 (grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj
      v₁Fun v₂Fun c₁ c₂ hc₁ hc₂) := by
  rw [satisfiesAss1_def]; intro k
  have hk := (grmBKdVPDE_term_cases hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj
    v₁Fun v₂Fun c₁ c₂ hc₁ hc₂ k).1
  have hκ : (grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj
      v₁Fun v₂Fun c₁ c₂ hc₁ hc₂).κ = 1 :=
    grmBKdVPDE_κ hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj v₁Fun v₂Fun c₁ c₂ hc₁ hc₂
  omega

/-- Complete 5-case critical value formula for `grmBKdVPDE` with `q₂ ≤ q₁`,
`v₁ = S₁.inf' hS₁ v₁Fun`, and `v₂ = S₂.inf' hS₂ v₂Fun`. -/
theorem criticalValue_grmBKdVPDE (hq : q₂ ≤ q₁) :
    let eq := grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj
      v₁Fun v₂Fun c₁ c₂ hc₁ hc₂
    let v₁ : ℕ := S₁.inf' hS₁ v₁Fun
    let v₂ : ℕ := S₂.inf' hS₂ v₂Fun
    ((q₁ : ℝ) * s₁ ≤ s₀ → criticalValue eq = 0) ∧
    ((q₂ : ℝ) * s₁ ≤ s₀ ∧ s₀ < (q₁ : ℝ) * s₁ →
      criticalValue eq = ((q₁ : ℝ) * s₁ - s₀) / (1 + (v₁ : ℝ))) ∧
    (s₀ < (q₁ : ℝ) * s₁ ∧ q₁ = q₂ →
      criticalValue eq = ((q₁ : ℝ) * s₁ - s₀) / (1 + ((min v₁ v₂ : ℕ) : ℝ))) ∧
    (s₀ < (q₂ : ℝ) * s₁ ∧ (q₂ : ℝ) * s₁ < (q₁ : ℝ) * s₁ ∧
        (1 + (v₁ : ℝ)) / ((q₁ : ℝ) * s₁ - s₀) ≤ (1 + (v₂ : ℝ)) / ((q₂ : ℝ) * s₁ - s₀) →
      criticalValue eq = ((q₁ : ℝ) * s₁ - s₀) / (1 + (v₁ : ℝ))) ∧
    (s₀ < (q₂ : ℝ) * s₁ ∧ (q₂ : ℝ) * s₁ < (q₁ : ℝ) * s₁ ∧
        (1 + (v₂ : ℝ)) / ((q₂ : ℝ) * s₁ - s₀) < (1 + (v₁ : ℝ)) / ((q₁ : ℝ) * s₁ - s₀) →
      criticalValue eq = ((q₂ : ℝ) * s₁ - s₀) / (1 + (v₂ : ℝ))) := by
  intro eq v₁ v₂
  have hκR : (eq.κ : ℝ) = 1 := by rw [grmBKdVPDE_κ]; norm_num
  have hq_real : (q₂ : ℝ) * s₁ ≤ (q₁ : ℝ) * s₁ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) (by linarith)
  have hcases := grmBKdVPDE_term_cases hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj
    v₁Fun v₂Fun c₁ c₂ hc₁ hc₂
  obtain ⟨⟨k₁, hk₁_x, hk₁_y⟩, ⟨k₂, hk₂_x, hk₂_y⟩⟩ := grmBKdVPDE_exists_mins hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁
    q₁ q₂ S₁ S₂ hS₁ hS₂ hdisj v₁Fun v₂Fun c₁ c₂ hc₁ hc₂
  have hcase_pos : ∀ {k₀ : Fin eq.numTerms} {q₀ v₀ : ℕ},
      termX eq k₀ = (q₀ : ℝ) * s₁ → termY (eq.terms k₀) = (v₀ : ℝ) → s₀ < (q₀ : ℝ) * s₁ →
      (s₀ < (q₁ : ℝ) * s₁ → (1 + (v₀ : ℝ)) / ((q₀ : ℝ) * s₁ - s₀) ≤
        (1 + (v₁ : ℝ)) / ((q₁ : ℝ) * s₁ - s₀)) →
      (s₀ < (q₂ : ℝ) * s₁ → (1 + (v₀ : ℝ)) / ((q₀ : ℝ) * s₁ - s₀) ≤
        (1 + (v₂ : ℝ)) / ((q₂ : ℝ) * s₁ - s₀)) →
      criticalValue eq = ((q₀ : ℝ) * s₁ - s₀) / (1 + (v₀ : ℝ)) := by
    intro k₀ q₀ v₀ hkx hky hlt hle1 hle2
    have hk₀ : k₀ ∈ slopeTerms eq := by
      rw [mem_slopeTerms_iff, grmBKdVPDE_s₀, hκR]; linarith
    have hslope₀ : edgeSlope eq k₀ = (1 + (v₀ : ℝ)) / ((q₀ : ℝ) * s₁ - s₀) := by
      rw [edgeSlope_def, grmBKdVPDE_s₀, hκR, hkx, hky, mul_one]
    have hS : (slopeTerms eq).Nonempty := ⟨k₀, hk₀⟩
    have hmin_eq : minSlope eq hS = edgeSlope eq k₀ := by
      refine le_antisymm (minSlope_le eq hS hk₀) ?_
      obtain ⟨k_star, hk_mem, heq⟩ := exists_mem_slopeTerms_eq_minSlope eq hS
      rw [heq, hslope₀, edgeSlope_def, grmBKdVPDE_s₀, hκR, mul_one]
      have hk_gt := (mem_slopeTerms_iff eq k_star).mp hk_mem
      rw [grmBKdVPDE_s₀, hκR, mul_one] at hk_gt
      rcases (hcases k_star).2 with ⟨hx, hv, hy⟩ | ⟨hx, hv, hy⟩
      · have hlt1 : s₀ < (q₁ : ℝ) * s₁ := by linarith
        rw [hx, hy]
        exact (hle1 hlt1).trans (div_le_div_of_nonneg_right
          (by linarith [(Nat.cast_le (α := ℝ)).mpr hv]) (sub_pos.mpr hlt1).le)
      · have hlt2 : s₀ < (q₂ : ℝ) * s₁ := by linarith
        rw [hx, hy]
        exact (hle2 hlt2).trans (div_le_div_of_nonneg_right
          (by linarith [(Nat.cast_le (α := ℝ)).mpr hv]) (sub_pos.mpr hlt2).le)
    rw [criticalValue_of_nonempty eq hS, hmin_eq, hslope₀, inv_div]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hle
    have hS : slopeTerms eq = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk; rw [mem_slopeTerms_iff, grmBKdVPDE_s₀, hκR, mul_one] at hk
      rcases (hcases k).2 with h1 | h2 <;> linarith
    exact criticalValue_of_empty eq hS
  · rintro ⟨hle2, hlt1⟩
    exact hcase_pos hk₁_x hk₁_y hlt1 (fun _ ↦ le_rfl) (fun h ↦ absurd h (not_lt.mpr hle2))
  · rintro ⟨hlt1, rfl⟩
    rcases le_total v₁ v₂ with hv | hv
    · rw [min_eq_left hv]
      exact hcase_pos hk₁_x hk₁_y hlt1 (fun _ ↦ le_rfl)
        (fun _ ↦ div_le_div_of_nonneg_right (by linarith [(Nat.cast_le (α := ℝ)).mpr hv])
          (sub_pos.mpr hlt1).le)
    · rw [min_eq_right hv]
      exact hcase_pos hk₂_x hk₂_y hlt1
        (fun _ ↦ div_le_div_of_nonneg_right (by linarith [(Nat.cast_le (α := ℝ)).mpr hv])
          (sub_pos.mpr hlt1).le)
        (fun _ ↦ le_rfl)
  · rintro ⟨hlt2, hlt12, hslope⟩
    exact hcase_pos hk₁_x hk₁_y (hlt2.trans hlt12) (fun _ ↦ le_rfl) (fun _ ↦ hslope)
  · rintro ⟨hlt2, hlt12, hslope⟩
    exact hcase_pos hk₂_x hk₂_y hlt2 (fun _ ↦ hslope.le) (fun _ ↦ le_rfl)

end GrmBKdVParams

private lemma criticalValue_grmBKdV_v0_q2_one
    {s₀ : ℝ} (hs₀ : 0 < s₀) {m₀ : ℂ → ℂ} (hm₀ : IsRegularMomentFunction s₀ m₀)
    {s₁ : ℝ} (hs₁ : 1 ≤ s₁) {m₁ : ℂ → ℂ} (hm₁ : IsRegularMomentFunction s₁ m₁)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁)
    (q₁ : ℕ) (hq : 1 < q₁) (c₁ c₂ : ℕ → HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁)))
    (hc₁ : ∀ r ∈ ({0} : Finset ℕ), evalTimeZero hρ₀ (c₁ r) ≠ 0)
    (hc₂ : ∀ r ∈ ({1} : Finset ℕ), evalTimeZero hρ₀ (c₂ r) ≠ 0) :
    criticalValue (grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ 1 {0} {1} ⟨0, by simp⟩ ⟨1, by simp⟩
      (fun h ↦ by omega) (fun _ ↦ 0) (fun _ ↦ 0) c₁ c₂ hc₁ hc₂) =
      if (q₁ : ℝ) * s₁ ≤ s₀ then 0 else (q₁ : ℝ) * s₁ - s₀ := by
  have h5 := criticalValue_grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ q₁ 1 {0} {1} ⟨0, by simp⟩
    ⟨1, by simp⟩ (fun h ↦ by omega) (fun _ ↦ 0) (fun _ ↦ 0) c₁ c₂ hc₁ hc₂ (by omega)
  dsimp only at h5
  have hv₁ : ({0} : Finset ℕ).inf' ⟨0, by simp⟩ (fun _ ↦ 0) = 0 := by simp
  have hv₂ : ({1} : Finset ℕ).inf' ⟨1, by simp⟩ (fun _ ↦ 0) = 0 := by simp
  by_cases hq_le : (q₁ : ℝ) * s₁ ≤ s₀
  · simp only [hq_le, ↓reduceIte]; exact h5.1 hq_le
  · simp only [hq_le, ↓reduceIte]
    have hlt_q : s₀ < (q₁ : ℝ) * s₁ := not_le.mp hq_le
    by_cases h1 : s₁ ≤ s₀
    · have hres := h5.2.1 ⟨by simpa using h1, hlt_q⟩
      rw [hv₁] at hres; simpa using hres
    · have hlt1 : s₀ < s₁ := not_le.mp h1
      have hq1 : (1 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq
      have hlt_1q : ((1 : ℕ) : ℝ) * s₁ < (q₁ : ℝ) * s₁ := by
        simpa using mul_lt_mul_of_pos_right hq1 (by linarith)
      have hden1 : 0 < s₁ - s₀ := sub_pos.mpr hlt1
      have hres := h5.2.2.2.1 ⟨by simpa using hlt1, hlt_1q, by
        rw [hv₁, hv₂]; norm_num at hlt_1q ⊢
        exact inv_anti₀ hden1 (by linarith)⟩
      rw [hv₁] at hres; simpa using hres

/-- Regular moment Korteweg–de Vries equation
`∂_{m₀;t} u + ∂_{m;x}^3 u - 6 u ∂_{m;x} u = f̃(t,x)` (`q₁ = 3, q₂ = 1, v₁ = v₂ = 0`). -/
noncomputable def kdvPDE
    {s₀ : ℝ} (hs₀ : 0 < s₀) {m₀ : ℂ → ℂ} (hm₀ : IsRegularMomentFunction s₀ m₀)
    {s₁ : ℝ} (hs₁ : 1 ≤ s₁) {m₁ : ℂ → ℂ} (hm₁ : IsRegularMomentFunction s₁ m₁)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) : NonlinearMomentPDE 1 :=
  grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ 3 1 {0} {1} ⟨0, by simp⟩ ⟨1, by simp⟩
    (fun h ↦ by omega) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ -1) (fun _ ↦ 6)
    (fun _ _ ↦ evalTimeZero_neg_one_ne_zero hρ₀ (fun _ ↦ hρ₁))
    (fun _ _ ↦ evalTimeZero_ofNat_ne_zero hρ₀ (fun _ ↦ hρ₁) 6)

/-- Assumption `ASS1` holds for `kdvPDE`. -/
theorem satisfiesAss1_kdvPDE
    {s₀ : ℝ} (hs₀ : 0 < s₀) {m₀ : ℂ → ℂ} (hm₀ : IsRegularMomentFunction s₀ m₀)
    {s₁ : ℝ} (hs₁ : 1 ≤ s₁) {m₁ : ℂ → ℂ} (hm₁ : IsRegularMomentFunction s₁ m₁)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) :
    SatisfiesAss1 (kdvPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁) := by
  rw [kdvPDE]; exact satisfiesAss1_grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Critical value of `kdvPDE`: `0` if `3 * s₁ ≤ s₀`, and `3 * s₁ - s₀` otherwise. -/
theorem criticalValue_kdvPDE
    {s₀ : ℝ} (hs₀ : 0 < s₀) {m₀ : ℂ → ℂ} (hm₀ : IsRegularMomentFunction s₀ m₀)
    {s₁ : ℝ} (hs₁ : 1 ≤ s₁) {m₁ : ℂ → ℂ} (hm₁ : IsRegularMomentFunction s₁ m₁)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) :
    criticalValue (kdvPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁) =
      if 3 * s₁ ≤ s₀ then 0 else 3 * s₁ - s₀ := by
  rw [kdvPDE]
  simpa using criticalValue_grmBKdV_v0_q2_one hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ 3 (by omega)
    (fun _ ↦ -1) (fun _ ↦ 6) _ _

/-- Regular moment Burgers equation
`∂_{m₀;t} u - ∂_{m;x}^2 u - 2 u ∂_{m;x} u = f̃(t,x)` (`q₁ = 2, q₂ = 1, v₁ = v₂ = 0`). -/
noncomputable def burgersPDE
    {s₀ : ℝ} (hs₀ : 0 < s₀) {m₀ : ℂ → ℂ} (hm₀ : IsRegularMomentFunction s₀ m₀)
    {s₁ : ℝ} (hs₁ : 1 ≤ s₁) {m₁ : ℂ → ℂ} (hm₁ : IsRegularMomentFunction s₁ m₁)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) : NonlinearMomentPDE 1 :=
  grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ 2 1 {0} {1} ⟨0, by simp⟩ ⟨1, by simp⟩
    (fun h ↦ by omega) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 2)
    (fun _ _ ↦ evalTimeZero_one_ne_zero hρ₀ (fun _ ↦ hρ₁))
    (fun _ _ ↦ evalTimeZero_ofNat_ne_zero hρ₀ (fun _ ↦ hρ₁) 2)

/-- Assumption `ASS1` holds for `burgersPDE`. -/
theorem satisfiesAss1_burgersPDE
    {s₀ : ℝ} (hs₀ : 0 < s₀) {m₀ : ℂ → ℂ} (hm₀ : IsRegularMomentFunction s₀ m₀)
    {s₁ : ℝ} (hs₁ : 1 ≤ s₁) {m₁ : ℂ → ℂ} (hm₁ : IsRegularMomentFunction s₁ m₁)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) :
    SatisfiesAss1 (burgersPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁) := by
  rw [burgersPDE]; exact satisfiesAss1_grmBKdVPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Critical value of `burgersPDE`: `0` if `2 * s₁ ≤ s₀`, and `2 * s₁ - s₀` otherwise. -/
theorem criticalValue_burgersPDE
    {s₀ : ℝ} (hs₀ : 0 < s₀) {m₀ : ℂ → ℂ} (hm₀ : IsRegularMomentFunction s₀ m₀)
    {s₁ : ℝ} (hs₁ : 1 ≤ s₁) {m₁ : ℂ → ℂ} (hm₁ : IsRegularMomentFunction s₁ m₁)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) :
    criticalValue (burgersPDE hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁) =
      if 2 * s₁ ≤ s₀ then 0 else 2 * s₁ - s₀ := by
  rw [burgersPDE]
  simpa using criticalValue_grmBKdV_v0_q2_one hs₀ hm₀ hs₁ hm₁ hρ₀ hρ₁ 2 (by omega)
    (fun _ ↦ 1) (fun _ ↦ 2) _ _

/-- Concrete `grmBKdVPDE` instance with `s₀ = 1, s₁ = 1, q₁ = 3, q₂ = 2, v₁ = 5, v₂ = 0`,
witnessing the numerator typo `(1 + v₂) / (q₁ s₁ - s₀)` instead of `(1 + v₁) / (q₁ s₁ - s₀)`. -/
noncomputable def grmBKdVL982CounterexamplePDE : NonlinearMomentPDE 1 :=
  grmBKdVPDE zero_lt_one (isRegularMomentFunction_gamma zero_lt_one)
    le_rfl (isRegularMomentFunction_gamma zero_lt_one) zero_lt_one zero_lt_one
    3 2 {0} {0} ⟨0, by simp⟩ ⟨0, by simp⟩ (fun h ↦ by omega)
    (fun _ ↦ 5) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ ↦ evalTimeZero_one_ne_zero zero_lt_one (fun _ ↦ zero_lt_one))
    (fun _ _ ↦ evalTimeZero_one_ne_zero zero_lt_one (fun _ ↦ zero_lt_one))

/-- Erratum disproof for the Burgers–KdV critical-value branch condition: on
`grmBKdVL982CounterexamplePDE` (`s₀ = 1, s₁ = 1, q₁ = 3, q₂ = 2, v₁ = 5, v₂ = 0`), both the
literal condition `(1 + v₂) / (q₁ s₁ - s₀) ≤ (1 + v₂) / (q₂ s₁ - s₀)` and the complementary
condition `(1 + v₂) / (q₂ s₁ - s₀) < (1 + v₁) / (q₁ s₁ - s₀)` hold simultaneously, and
`(q₁ s₁ - s₀) / (1 + v₁) = 1 / 3` contradicts `criticalValue = 1`. -/
theorem grmBKdV_literal_L982_contradicts_criticalValue :
    let s₀ : ℝ := 1; let s₁ : ℝ := 1; let q₁ : ℕ := 3; let q₂ : ℕ := 2
    let v₁ : ℕ := 5; let v₂ : ℕ := 0
    (s₀ < (q₂ : ℝ) * s₁ ∧ (q₂ : ℝ) * s₁ < (q₁ : ℝ) * s₁) ∧
    (1 + (v₂ : ℝ)) / ((q₁ : ℝ) * s₁ - s₀) ≤ (1 + (v₂ : ℝ)) / ((q₂ : ℝ) * s₁ - s₀) ∧
    (1 + (v₂ : ℝ)) / ((q₂ : ℝ) * s₁ - s₀) < (1 + (v₁ : ℝ)) / ((q₁ : ℝ) * s₁ - s₀) ∧
    criticalValue grmBKdVL982CounterexamplePDE = 1 ∧
    ((q₁ : ℝ) * s₁ - s₀) / (1 + (v₁ : ℝ)) ≠ criticalValue grmBKdVL982CounterexamplePDE := by
  intro s₀ s₁ q₁ q₂ v₁ v₂
  have h5 := criticalValue_grmBKdVPDE zero_lt_one (isRegularMomentFunction_gamma zero_lt_one)
    le_rfl (isRegularMomentFunction_gamma zero_lt_one) zero_lt_one zero_lt_one
    3 2 {0} {0} ⟨0, by simp⟩ ⟨0, by simp⟩ (fun h ↦ by omega)
    (fun _ ↦ 5) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ ↦ evalTimeZero_one_ne_zero zero_lt_one (fun _ ↦ zero_lt_one))
    (fun _ _ ↦ evalTimeZero_one_ne_zero zero_lt_one (fun _ ↦ zero_lt_one)) (by omega)
  dsimp only at h5
  have hv₁ : ({0} : Finset ℕ).inf' ⟨0, by simp⟩ (fun _ ↦ 5) = 5 := by simp
  have hv₂ : ({0} : Finset ℕ).inf' ⟨0, by simp⟩ (fun _ ↦ 0) = 0 := by simp
  have hcv : criticalValue grmBKdVL982CounterexamplePDE = 1 := by
    have hres := h5.2.2.2.2 ⟨by norm_num, by norm_num, by rw [hv₁, hv₂]; norm_num⟩
    rw [hv₂] at hres; norm_num at hres
    simpa [grmBKdVL982CounterexamplePDE] using hres
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, hcv, ?_⟩
  rw [hcv]; norm_num [s₀, s₁, q₁, v₁]

end GrmBKdV

/-! ### Section 6.3 (`\label{EQExKC}`, `L1447–1458`): Cauchy–Kovalevskaya Comparison Example -/

section CauchyKovalevskayaExample

/-- The Cauchy–Kovalevskaya comparison PDE `∂_t^3 u + ∂_t ∂_x u + (∂_x^2 u)^3 = 0`
(`N = 1, κ = 3, s₀ = s₁ = 1, m₀ = m₁ = Γ(1 + ·)`). -/
@[expose] noncomputable def cauchyKovalevskayaExamplePDE {ρ₀ ρ₁ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) : NonlinearMomentPDE 1 :=
  let hc : ∀ _ : 0 < ρ₀, evalTimeZero hρ₀
      (-1 : HolomorphicPolydisc (Fin.cons ρ₀ (fun _ : Fin 1 ↦ ρ₁))) ≠ 0 := fun _ h ↦ by
    rw [map_neg, map_one, neg_eq_zero] at h
    have hz := congrArg (fun f : HolomorphicPolydisc (fun _ : Fin 1 ↦ ρ₁) ↦
      HolomorphicOn.extend f 0) h
    rw [HolomorphicOn.extend_one (zero_mem_polydisc fun _ ↦ hρ₁),
      HolomorphicOn.extend_zero] at hz
    exact one_ne_zero hz
  let t0 : MomentPdeTerm 1 3 ρ₀ (fun _ : Fin 1 ↦ ρ₁) :=
    { n := 1, hn := Nat.one_pos, i := fun _ ↦ 1, hi := fun _ ↦ Nat.one_lt_succ_succ 1,
      q := fun _ _ ↦ 1, r := fun _ ↦ 1, hr := fun _ ↦ le_rfl,
      hiq_inj := fun _ _ _ ↦ Subsingleton.elim _ _, v := 0, coeff := -1, coeff_t0_ne_zero := hc }
  let t1 : MomentPdeTerm 1 3 ρ₀ (fun _ : Fin 1 ↦ ρ₁) :=
    { n := 1, hn := Nat.one_pos, i := fun _ ↦ 0, hi := fun _ ↦ Nat.succ_pos 2,
      q := fun _ _ ↦ 2, r := fun _ ↦ 3, hr := fun _ ↦ by omega,
      hiq_inj := fun _ _ _ ↦ Subsingleton.elim _ _, v := 0, coeff := -1, coeff_t0_ne_zero := hc }
  { s₀ := 1, hs₀ := zero_lt_one, m₀ := gammaMomentFunction 1,
    hm₀ := isRegularMomentFunction_gamma zero_lt_one, s := fun _ ↦ 1, hs := fun _ ↦ le_rfl,
    m := fun _ ↦ gammaMomentFunction 1, hm := fun _ ↦ isRegularMomentFunction_gamma zero_lt_one,
    ρ₀ := ρ₀, hρ₀ := hρ₀, ρ := fun _ ↦ ρ₁, hρ := fun _ ↦ hρ₁, κ := 3, hκ := by omega,
    numTerms := 2, hnumTerms := Nat.zero_lt_two,
    terms := fun k ↦ if (k : ℕ) = 0 then t0 else t1,
    terms_inj := by
      intro k₁ k₂ h; dsimp only at h
      fin_cases k₁ <;> fin_cases k₂ <;> try rfl
      · change t0.signature = t1.signature at h
        have hm : ((1, fun _ : Fin 1 ↦ 1), 1) ∈ t0.signature := by
          rw [MomentPdeTerm.mem_signature_iff]; exact ⟨0, rfl⟩
        rw [h, MomentPdeTerm.mem_signature_iff] at hm
        rcases hm with ⟨_, ht⟩
        have hi := congrArg (fun p ↦ p.1.1) ht; dsimp only [t1] at hi; omega
      · change t1.signature = t0.signature at h
        have hm : ((1, fun _ : Fin 1 ↦ 1), 1) ∈ t0.signature := by
          rw [MomentPdeTerm.mem_signature_iff]; exact ⟨0, rfl⟩
        rw [← h, MomentPdeTerm.mem_signature_iff] at hm
        rcases hm with ⟨_, ht⟩
        have hi := congrArg (fun p ↦ p.1.1) ht; dsimp only [t1] at hi; omega }

@[simp] theorem cauchyKovalevskayaExamplePDE_s₀ {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) :
    (cauchyKovalevskayaExamplePDE hρ₀ hρ₁).s₀ = 1 := rfl

@[simp] theorem cauchyKovalevskayaExamplePDE_κ {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) :
    (cauchyKovalevskayaExamplePDE hρ₀ hρ₁).κ = 3 := rfl

@[simp] theorem cauchyKovalevskayaExamplePDE_numTerms {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) :
    (cauchyKovalevskayaExamplePDE hρ₀ hρ₁).numTerms = 2 := rfl

/-- Assumption `ASS1` holds for `cauchyKovalevskayaExamplePDE`. -/
theorem satisfiesAss1_cauchyKovalevskayaExamplePDE {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) :
    SatisfiesAss1 (cauchyKovalevskayaExamplePDE hρ₀ hρ₁) := by
  rw [satisfiesAss1_def]; intro k
  fin_cases k
  · change ∑ _ : Fin 1, 1 * 1 < 3 + 0; rw [Fin.sum_univ_one]; norm_num
  · change ∑ _ : Fin 1, 3 * 0 < 3 + 0; rw [Fin.sum_univ_one]; norm_num

/-- The critical value of `cauchyKovalevskayaExamplePDE` equals `1`. -/
theorem criticalValue_cauchyKovalevskayaExamplePDE {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) :
    criticalValue (cauchyKovalevskayaExamplePDE hρ₀ hρ₁) = 1 := by
  let eq := cauchyKovalevskayaExamplePDE hρ₀ hρ₁
  have hκR : (eq.κ : ℝ) = 3 := by rw [cauchyKovalevskayaExamplePDE_κ]; norm_num
  let k0 : Fin eq.numTerms := ⟨0, eq.hnumTerms⟩
  let k1 : Fin eq.numTerms := ⟨1, by rw [cauchyKovalevskayaExamplePDE_numTerms]; omega⟩
  have hx0 : termX eq k0 = 2 := by
    rw [termX_def]
    change ∑ _ : Fin 1,
      ((1 : ℝ) * (1 : ℕ) * (1 : ℕ) + (1 : ℕ) * weightedOrder (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ ↦ 1)) = 2
    rw [Fin.sum_univ_one, weightedOrder_fin1]; norm_num
  have hx1 : termX eq k1 = 6 := by
    rw [termX_def]
    change ∑ _ : Fin 1,
      ((1 : ℝ) * (3 : ℕ) * (0 : ℕ) + (3 : ℕ) * weightedOrder (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ ↦ 2)) = 6
    rw [Fin.sum_univ_one, weightedOrder_fin1]; norm_num
  have hy1 : termY (eq.terms k1) = 0 := by
    rw [termY_def]; simp [eq, k1, cauchyKovalevskayaExamplePDE]
  have h1_mem : k1 ∈ slopeTerms eq := by
    rw [mem_slopeTerms_iff, cauchyKovalevskayaExamplePDE_s₀, hκR, hx1]
    norm_num
  have hS : (slopeTerms eq).Nonempty := ⟨k1, h1_mem⟩
  have hedge1 : edgeSlope eq k1 = 1 := by
    rw [edgeSlope_def, cauchyKovalevskayaExamplePDE_s₀, hκR, hx1, hy1]
    norm_num
  have hmin_eq : minSlope eq hS = 1 := by
    refine le_antisymm ((minSlope_le eq hS h1_mem).trans_eq hedge1) ?_
    obtain ⟨k_star, hk_mem, hmin⟩ := exists_mem_slopeTerms_eq_minSlope eq hS
    rw [mem_slopeTerms_iff, cauchyKovalevskayaExamplePDE_s₀, hκR] at hk_mem
    have hk_lt : (k_star : ℕ) < 2 := lt_of_lt_of_eq k_star.isLt
      (cauchyKovalevskayaExamplePDE_numTerms hρ₀ hρ₁)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk_lt with h0 | h1
    · have hk0 : k_star = k0 := Fin.ext (Nat.lt_one_iff.mp h0)
      rw [hk0, hx0] at hk_mem; norm_num at hk_mem
    · have hk1 : k_star = k1 := Fin.ext h1
      rw [hmin, hk1, hedge1]
  rw [criticalValue_of_nonempty eq hS, hmin_eq, inv_one]

/-- Formal solutions of `cauchyKovalevskayaExamplePDE` coincide with solutions of
`∂_t^3 u + ∂_t ∂_x u + (∂_x^2 u)^3 = 0` with the corresponding initial Taylor data at `t = 0`. -/
theorem isFormalSolution_cauchyKovalevskayaExamplePDE_iff {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρ₁ : 0 < ρ₁) (φ : Fin 3 → HolomorphicPolydisc (fun _ : Fin 1 ↦ ρ₁))
    (u : PowerSeries (HolomorphicPolydisc (fun _ : Fin 1 ↦ ρ₁))) :
    IsFormalSolution (cauchyKovalevskayaExamplePDE hρ₀ hρ₁) φ 0 u ↔
      ((PowerSeries.derivative^[3]) u + PowerSeries.derivative (powerSeriesPartialDeriv 0 u) +
          (powerSeriesPartialDeriv 0 (powerSeriesPartialDeriv 0 u)) ^ 3 = 0 ∧
        ∀ j : Fin 3,
          evalTimeZeroPowerSeries (gammaMomentFunction 1)
            ((PowerSeries.derivative^[j.1]) u) = φ j) := by
  have hm_deriv : ∀ (k : ℕ) (w : PowerSeries (HolomorphicPolydisc (fun _ : Fin 1 ↦ ρ₁))),
      ((momentDerivT (gammaMomentFunction 1)) ^ k) w = (PowerSeries.derivative^[k]) w := by
    intro k w; induction k with
    | zero => simp
    | succ k ih =>
      rw [Module.End.iterate_succ', LinearMap.comp_apply, ih,
        momentDerivT_gamma_one_eq_derivative, Function.iterate_succ_apply']
  have hp_deriv : ∀ (q : ℕ) (w : PowerSeries (HolomorphicPolydisc (fun _ : Fin 1 ↦ ρ₁))),
      powerSeriesMomentDerivMulti (fun _ : Fin 1 ↦ isRegularMomentFunction_gamma zero_lt_one)
        (fun _ ↦ hρ₁) (fun _ ↦ q) w = ((powerSeriesPartialDeriv 0) ^ q) w := by
    intro q w; refine PowerSeries.ext fun j ↦ ?_
    rw [coeff_powerSeriesMomentDerivMulti]
    have hq : (fun _ : Fin 1 ↦ q) = Pi.single 0 q := by ext d; fin_cases d; simp
    rw [hq, momentDerivMultiPolydisc_gamma_one_eq_partialDerivMulti, partialDerivMulti_apply_single]
    clear hq; induction q with
    | zero => simp
    | succ q ih =>
      rw [Module.End.iterate_succ', LinearMap.comp_apply,
        Module.End.iterate_succ', LinearMap.comp_apply, coeff_powerSeriesPartialDeriv, ih]
  have ht0 : pdePolyTermVal (cauchyKovalevskayaExamplePDE hρ₀ hρ₁)
      ((cauchyKovalevskayaExamplePDE hρ₀ hρ₁).terms ⟨0, Nat.zero_lt_two⟩) u =
      -PowerSeries.derivative (powerSeriesPartialDeriv 0 u) := by
    have h0 : pdePolyTermVal (cauchyKovalevskayaExamplePDE hρ₀ hρ₁)
        ((cauchyKovalevskayaExamplePDE hρ₀ hρ₁).terms ⟨0, Nat.zero_lt_two⟩) u =
        ((PowerSeries.X : PowerSeries (HolomorphicPolydisc (fun _ : Fin 1 ↦ ρ₁))) ^ 0 *
          ofAnalyticSpacetime hρ₀ (fun _ ↦ hρ₁) (-1)) *
          (∏ _ : Fin 1, (momentDerivT (gammaMomentFunction 1) ^ 1)
            (powerSeriesMomentDerivMulti (fun _ : Fin 1 ↦ isRegularMomentFunction_gamma zero_lt_one)
              (fun _ ↦ hρ₁) (fun _ ↦ 1) u) ^ 1) :=
      pdePolyTermVal_def _ _ _
    rw [h0, hp_deriv 1 u, hm_deriv 1]
    simp only [pow_zero, one_mul, map_neg, map_one, Fin.prod_univ_one, pow_one,
      Function.iterate_one]
    exact neg_one_mul _
  have ht1 : pdePolyTermVal (cauchyKovalevskayaExamplePDE hρ₀ hρ₁)
      ((cauchyKovalevskayaExamplePDE hρ₀ hρ₁).terms ⟨1, Nat.one_lt_two⟩) u =
      -(powerSeriesPartialDeriv 0 (powerSeriesPartialDeriv 0 u)) ^ 3 := by
    have h1 : pdePolyTermVal (cauchyKovalevskayaExamplePDE hρ₀ hρ₁)
        ((cauchyKovalevskayaExamplePDE hρ₀ hρ₁).terms ⟨1, Nat.one_lt_two⟩) u =
        ((PowerSeries.X : PowerSeries (HolomorphicPolydisc (fun _ : Fin 1 ↦ ρ₁))) ^ 0 *
          ofAnalyticSpacetime hρ₀ (fun _ ↦ hρ₁) (-1)) *
          (∏ _ : Fin 1, (momentDerivT (gammaMomentFunction 1) ^ 0)
            (powerSeriesMomentDerivMulti (fun _ : Fin 1 ↦ isRegularMomentFunction_gamma zero_lt_one)
              (fun _ ↦ hρ₁) (fun _ ↦ 2) u) ^ 3) :=
      pdePolyTermVal_def _ _ _
    rw [h1, hp_deriv 2 u, hm_deriv 0]
    simp only [pow_zero, one_mul, map_neg, map_one, Fin.prod_univ_one, Function.iterate_zero, id_eq]
    rw [show (powerSeriesPartialDeriv 0 ^ 2) u =
        powerSeriesPartialDeriv 0 (powerSeriesPartialDeriv 0 u) by rw [pow_two]; rfl]
    exact neg_one_mul _
  have hop : @Eq (PowerSeries (HolomorphicPolydisc (fun _ : Fin 1 ↦ ρ₁)))
      (pdePolyOp (cauchyKovalevskayaExamplePDE hρ₀ hρ₁) u)
      (-PowerSeries.derivative (powerSeriesPartialDeriv 0 u) -
        (powerSeriesPartialDeriv 0 (powerSeriesPartialDeriv 0 u)) ^ 3) := by
    refine (pdePolyOp_def (cauchyKovalevskayaExamplePDE hρ₀ hρ₁) u).trans ?_
    have hsum : (∑ k : Fin (cauchyKovalevskayaExamplePDE hρ₀ hρ₁).numTerms,
        pdePolyTermVal (cauchyKovalevskayaExamplePDE hρ₀ hρ₁)
          ((cauchyKovalevskayaExamplePDE hρ₀ hρ₁).terms k) u) =
        pdePolyTermVal (cauchyKovalevskayaExamplePDE hρ₀ hρ₁)
          ((cauchyKovalevskayaExamplePDE hρ₀ hρ₁).terms ⟨0, Nat.zero_lt_two⟩) u +
        pdePolyTermVal (cauchyKovalevskayaExamplePDE hρ₀ hρ₁)
          ((cauchyKovalevskayaExamplePDE hρ₀ hρ₁).terms ⟨1, Nat.one_lt_two⟩) u :=
      Fin.sum_univ_two _
    rw [hsum, ht0, ht1]
    exact (sub_eq_add_neg (-PowerSeries.derivative (powerSeriesPartialDeriv 0 u))
      ((powerSeriesPartialDeriv 0 (powerSeriesPartialDeriv 0 u)) ^ 3)).symm
  refine (isFormalSolution_def (cauchyKovalevskayaExamplePDE hρ₀ hρ₁) φ 0 u).trans ?_
  refine and_congr ?_ ?_
  · have hsub :
        (momentDerivT (gammaMomentFunction 1) ^ 3) u -
          (show PowerSeries (HolomorphicPolydisc (fun _ : Fin 1 ↦ ρ₁)) from
            pdePolyOp (cauchyKovalevskayaExamplePDE hρ₀ hρ₁) u) =
        (PowerSeries.derivative^[3]) u + PowerSeries.derivative (powerSeriesPartialDeriv 0 u) +
          (powerSeriesPartialDeriv 0 (powerSeriesPartialDeriv 0 u)) ^ 3 := by
      rw [hm_deriv 3 u, hop]
      ring
    exact iff_of_eq (congrArg (· = 0) hsub)
  · change (∀ j : Fin 3, evalTimeZeroPowerSeries (gammaMomentFunction 1)
        ((momentDerivT (gammaMomentFunction 1) ^ j.1) u) = φ j) ↔ _
    simp_rw [hm_deriv]

end CauchyKovalevskayaExample

end Papers.arxiv_2309_01702
