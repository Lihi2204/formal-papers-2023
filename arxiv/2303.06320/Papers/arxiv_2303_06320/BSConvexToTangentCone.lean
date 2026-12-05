module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuni Iwamasa, "Characterizations of the set
   of integer points in an integral bisubmodular polyhedron", arXiv:2303.06320 (v1),
   https://arxiv.org/abs/2303.06320v1. Original paper copyright (c) 2023 Yuni Iwamasa, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2303_06320.BidirectedHalfIntegrality
public import Papers.arxiv_2303_06320.BasicSteps
public import Papers.arxiv_2303_06320.PolyhedronNonemptiness

import PaperLib.Optimization.Conic.FinitelyGenerated

/-!
# From BS-Convex Sets to Tangent-Cone Half-Integral Exchange `(BS-EXC)`

Formalization of the `(a) ⇒ (c)` implication of Theorem 3 and
the converse direction of Proposition 2 from Yuni Iwamasa,
*Characterizations of the set of integer points in an integral bisubmodular polyhedron*
(`arXiv:2303.06320v1`, Sections 2 and 3.2):

1. **BS-convex sets satisfy `(BS-EXC)` (`IsBSConvexSet.hasBSExchange`)**: given
   `B = P(f) ∩ ℤ^V` for an integral bisubmodular function `f` and `p, q ∈ B`, form the
   standard-form LP minimizing `∑_{α ∈ Φ_B(p)} v(α) μ_α` subject to
   `∑_{α ∈ Φ_B(p)} μ_α α = q - p` and `μ ≥ 0`:
   - **(i) Feasibility**: via convexity of `P(f)` and `cone_feasibleStepSet_eq_polyTangentCone`.
   - **(ii) Zero optimal value**: via `LinearProgramming.exists_isPrimalOptimal_of_bddBelow`,
     strict subadditivity `dirViolation_add_lt_of_exists_mul_neg`, and the step-combination closure
     lemmas `mem_feasibleStepSet_of_add_neg_single` and
     `pair_or_singles_mem_feasibleStepSet_of_cancel`.
   - **(iii) Half-integral optimal solution**: via
     `exists_halfIntegral_isPrimalOptimal_of_isBidirectedMatrix`, extracting nonnegative integers
     `m_α = 2 μ_α` supported on `Φ_B(p, q)` such that `2 p + ∑ α = 2 q`.
2. **Proposition 2 converse (`IsIntBisubmodular.isJumpSystem_polyhedron_inter_intPoints`)**: every
   integral bisubmodular polyhedron's integer-point set `P(f) ∩ ℤ^V` is a jump system (and is
   nonempty by `exists_mem_intBisubmodularPolyhedron`).

## Main declarations

- `Papers.arxiv_2303_06320.IsBSConvexSet.hasBSExchange`,
  `Papers.arxiv_2303_06320.IsBSConvexSet.hasDeltaExchange`,
  `Papers.arxiv_2303_06320.IsBSConvexSet.isJumpSystem`.
- `Papers.arxiv_2303_06320.IsIntBisubmodular.isBSConvexSet_polyhedron`,
  `Papers.arxiv_2303_06320.IsIntBisubmodular.isJumpSystem_polyhedron_inter_intPoints`.

## Source correspondence

- `arXiv:2303.06320v1`, Section 3.2 (`\label{subsec:a=>c}`, lines 549–725):
  `Papers.arxiv_2303_06320.IsBSConvexSet.hasBSExchange`.
- `arXiv:2303.06320v1`, Section 2 (`\label{prop:jump system}`, converse direction, lines 325–328):
  `Papers.arxiv_2303_06320.IsIntBisubmodular.isJumpSystem_polyhedron_inter_intPoints`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06320

open scoped Matrix
open Combinatorics

section BSConvexToBSExchange

variable {V : Type*} [Fintype V]

private lemma exists_signType_of_mem_neg_one_one {s : ℤ} (hs : s ∈ ({-1, 1} : Set ℤ)) :
    ∃ st : SignType, st ≠ 0 ∧ (st : ℤ) = s := by
  rcases hs with rfl | rfl
  · exact ⟨-1, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩

private lemma signType_eq_neg_of_mul_lt_zero {a b : SignType} (ha : a ≠ 0) (hb : b ≠ 0)
    (hmul : (a : ℤ) * (b : ℤ) < 0) : b = -a := by
  cases a <;> cases b <;> simp_all

private lemma signType_single_add_nonneg_of_ne_neg {V : Type*} [DecidableEq V]
    {v w : V} {sv sw : SignType} (hsv : sv ≠ 0) (hsw : sw ≠ 0)
    (hne : (Pi.single v (sv : ℤ) : V → ℤ) ≠ -Pi.single w (sw : ℤ)) (x : V) :
    0 ≤ (Pi.single v (sv : ℤ) : V → ℤ) x * (Pi.single w (sw : ℤ) : V → ℤ) x := by
  by_cases hxv : x = v
  · subst hxv
    by_cases hvw : x = w
    · subst hvw
      have heq : sv = sw := by
        cases sv <;> cases sw
        all_goals first
          | exact absurd rfl hsv
          | exact absurd rfl hsw
          | rfl
          | exact absurd (by simp [Pi.single_neg]) hne
      rw [heq, Pi.single_eq_same]
      cases sw <;> simp_all
    · simp [Pi.single_eq_of_ne hvw]
  · simp [Pi.single_eq_of_ne hxv]

private lemma root_decomp_at [DecidableEq V] {α : V → ℤ} (hα : α ∈ rootStepSet V)
    {u : V} (hu : α u ≠ 0) :
    (∃ su : SignType, su ≠ 0 ∧ α = Pi.single u (su : ℤ) ∧ α u = (su : ℤ)) ∨
      (∃ (v : V) (su sv : SignType), v ≠ u ∧ su ≠ 0 ∧ sv ≠ 0 ∧
        α = Pi.single v (sv : ℤ) + Pi.single u (su : ℤ) ∧ α u = (su : ℤ)) := by
  rcases mem_rootStepSet_iff_single_or_pair.mp hα with
      ⟨a, sa, hsa, rfl⟩ | ⟨a, b, hab, sa, hsa, sb, hsb, rfl⟩
  · have hua : u = a := by by_contra hne; exact hu (by simp [hne])
    subst hua
    obtain ⟨st, hst, rfl⟩ := exists_signType_of_mem_neg_one_one hsa
    exact Or.inl ⟨st, hst, rfl, by simp⟩
  · obtain ⟨sta, hsta, rfl⟩ := exists_signType_of_mem_neg_one_one hsa
    obtain ⟨stb, hstb, rfl⟩ := exists_signType_of_mem_neg_one_one hsb
    have hua : u = a ∨ u = b := by
      by_contra hnone
      push Not at hnone
      exact hu (by simp [Pi.single_eq_of_ne hnone.1, Pi.single_eq_of_ne hnone.2])
    rcases hua with rfl | rfl
    · refine Or.inr ⟨b, sta, stb, hab.symm, hsta, hstb, add_comm _ _, ?_⟩
      simp [Pi.single_eq_of_ne hab]
    · refine Or.inr ⟨a, stb, sta, hab, hstb, hsta, rfl, ?_⟩
      simp [Pi.single_eq_of_ne hab.symm]

private lemma cancel_decompose
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f)
    {B : Set (V → ℤ)}
    (hB : B = {q : V → ℤ | Pi.intCastAddMonoidHom V q ∈ intBisubmodularPolyhedron f})
    {p : V → ℤ} (hp : p ∈ B) {α₀ α₁ : V → ℤ}
    (h0 : α₀ ∈ feasibleStepSet B p) (h1 : α₁ ∈ feasibleStepSet B p)
    (hneg : ∃ u : V, α₀ u * α₁ u < 0) :
    α₀ + α₁ = 0 ∨
      α₀ + α₁ ∈ feasibleStepSet B p ∨
      ∃ γ₁ ∈ feasibleStepSet B p, ∃ γ₂ ∈ feasibleStepSet B p,
        α₀ + α₁ = γ₁ + γ₂ ∧ ∀ x : V, 0 ≤ γ₁ x * γ₂ x := by
  classical
  obtain ⟨u, hu_neg⟩ := hneg
  have hu0 : α₀ u ≠ 0 := fun h ↦ by simp [h] at hu_neg
  have hu1 : α₁ u ≠ 0 := fun h ↦ by simp [h] at hu_neg
  have hsingle_pair : ∀ {x₀ x₁ : V → ℤ} {su : SignType},
      x₀ ∈ feasibleStepSet B p → x₁ ∈ feasibleStepSet B p →
      su ≠ 0 → x₀ = Pi.single u (su : ℤ) → x₀ u = (su : ℤ) →
      (∃ (w : V) (tu tw : SignType), w ≠ u ∧ tu ≠ 0 ∧ tw ≠ 0 ∧
        x₁ = (Pi.single w (tw : ℤ) : V → ℤ) + Pi.single u (tu : ℤ) ∧ x₁ u = (tu : ℤ)) →
      x₀ u * x₁ u < 0 → x₀ + x₁ ∈ feasibleStepSet B p := by
    rintro x₀ x₁ su hx₀ hx₁ hsu rfl hxu₀ ⟨w, tu, tw, _, htu, htw, rfl, hxu₁⟩ hx_neg
    rw [hxu₀, hxu₁] at hx_neg
    have htu_eq : tu = -su := signType_eq_neg_of_mul_lt_zero hsu htu hx_neg
    subst htu_eq
    have hx₁' : -(Pi.single u (su : ℤ) : V → ℤ) + Pi.single w (tw : ℤ) ∈
        feasibleStepSet B p := by
      simpa [SignType.coe_neg, Pi.single_neg, add_comm] using hx₁
    have hmem := mem_feasibleStepSet_of_add_neg_single hf hB hp hsu htw hx₀ hx₁'
    have hsum : (Pi.single u (su : ℤ) : V → ℤ) +
        (Pi.single w (tw : ℤ) + Pi.single u ((-su : SignType) : ℤ)) =
        Pi.single w (tw : ℤ) := by
      ext v
      by_cases hvu : v = u <;> simp [hvu, SignType.coe_neg]
    rwa [hsum]
  rcases root_decomp_at (mem_feasibleStepSet_iff.mp h0).1 hu0 with
      ⟨su, hsu, rfl, h0u⟩ | ⟨v, su, sv, hvu, hsu, hsv, rfl, h0u⟩ <;>
    rcases root_decomp_at (mem_feasibleStepSet_iff.mp h1).1 hu1 with
      ⟨tu, htu, rfl, h1u⟩ | ⟨w, tu, tw, hwu, htu, htw, rfl, h1u⟩
  · left
    rw [h0u, h1u] at hu_neg
    have htu_eq : tu = -su := signType_eq_neg_of_mul_lt_zero hsu htu hu_neg
    subst htu_eq
    ext z
    by_cases hzu : z = u <;> simp [hzu, SignType.coe_neg]
  · right; left
    exact hsingle_pair h0 h1 hsu rfl h0u ⟨w, tu, tw, hwu, htu, htw, rfl, h1u⟩ hu_neg
  · right; left
    rw [add_comm]
    exact hsingle_pair h1 h0 htu rfl h1u
      ⟨v, su, sv, hvu, hsu, hsv, rfl, h0u⟩ (by rw [mul_comm]; exact hu_neg)
  · rw [h0u, h1u] at hu_neg
    have htu_eq : tu = -su := signType_eq_neg_of_mul_lt_zero hsu htu hu_neg
    subst htu_eq
    have hsum_eq : (Pi.single v (sv : ℤ) + Pi.single u (su : ℤ)) +
        ((Pi.single w (tw : ℤ) : V → ℤ) + Pi.single u ((-su : SignType) : ℤ)) =
        Pi.single v (sv : ℤ) + Pi.single w (tw : ℤ) := by
      ext z
      by_cases hzu : z = u <;> simp [hzu, SignType.coe_neg]; ring
    by_cases hneg_vw : (Pi.single v (sv : ℤ) : V → ℤ) = -Pi.single w (tw : ℤ)
    · left
      rw [hsum_eq, hneg_vw, neg_add_cancel]
    · have h1' : -Pi.single u (su : ℤ) + Pi.single w (tw : ℤ) ∈ feasibleStepSet B p := by
        simpa [SignType.coe_neg, Pi.single_neg,
          add_comm (Pi.single w (tw : ℤ) : V → ℤ)] using h1
      rcases pair_or_singles_mem_feasibleStepSet_of_cancel hf hB hp hsv hsu htw h0 h1' hneg_vw
          with hpair | ⟨hv_mem, hw_mem⟩
      · right; left
        rwa [hsum_eq]
      · right; right
        exact ⟨Pi.single v (sv : ℤ), hv_mem, Pi.single w (tw : ℤ), hw_mem, hsum_eq,
          signType_single_add_nonneg_of_ne_neg hsv htw hneg_vw⟩

/-- Every BS-convex set `B ⊆ V → ℤ` satisfies the tangent-cone half-integral exchange axiom
`(BS-EXC)`. -/
theorem IsBSConvexSet.hasBSExchange {B : Set (V → ℤ)} (hB : IsBSConvexSet B) :
    HasBSExchange B := by
  classical
  obtain ⟨_, f, hf, hBeq⟩ := hB
  rw [hasBSExchange_iff_two_smul_eq]
  intro p hp q hq
  let S : Finset (V → ℤ) := (finite_feasibleStepSet B p).toFinset
  have hS_iff : ∀ α : V → ℤ, α ∈ S ↔ α ∈ feasibleStepSet B p := fun α ↦ Set.Finite.mem_toFinset _
  let A : Matrix V S ℤ := Matrix.of fun u α ↦ α.1 u
  let A_ℝ : Matrix V S ℝ := A.map (Int.cast : ℤ → ℝ)
  let b : V → ℤ := q - p
  let b_ℝ : V → ℝ := fun u ↦ (b u : ℝ)
  let c : S → ℤ := fun α ↦ (dirViolation p q α.1 : ℤ)
  let c_ℝ : S → ℝ := fun α ↦ (c α : ℝ)
  have hA_bidir : IsBidirectedMatrix A := by
    intro α
    have hα_root : α.1 ∈ rootStepSet V :=
      (mem_feasibleStepSet_iff.mp ((hS_iff α.1).mp α.2)).1
    have hnorm := l1NormInt_eq_one_or_two_of_mem_rootStepSet hα_root
    rw [l1NormInt_def] at hnorm
    simpa [A] using hnorm.elim (fun h ↦ h.le.trans (by norm_num)) (fun h ↦ h.le)
  have hmulVec_eq : ∀ (μ : S → ℝ) (u : V),
      (A_ℝ *ᵥ μ) u = ∑ α : S, μ α * (Pi.intCastAddMonoidHom V α.1 u) := fun μ u ↦ by
    simp only [A_ℝ, A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      Pi.intCastAddMonoidHom_apply]
    exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  have hc_nonneg : ∀ α : S, 0 ≤ c_ℝ α := fun α ↦ by
    change 0 ≤ ((dirViolation p q α.1 : ℕ) : ℝ)
    exact Nat.cast_nonneg _
  have hfeas : ∃ μ : S → ℝ, LinearProgramming.IsPrimalFeasible A_ℝ b_ℝ μ := by
    let p_ℝ := Pi.intCastAddMonoidHom V p
    let q_ℝ := Pi.intCastAddMonoidHom V q
    have hp_P : p_ℝ ∈ intBisubmodularPolyhedron f := by rw [hBeq] at hp; exact hp
    have hq_P : q_ℝ ∈ intBisubmodularPolyhedron f := by rw [hBeq] at hq; exact hq
    have hq_cone : q_ℝ - p_ℝ ∈
        PointedCone.hull ℝ (Pi.intCastAddMonoidHom V '' feasibleStepSet B p) := by
      have hsub := sub_mem_polyTangentCone (C := intBisubmodularPolyhedron f) (p := p_ℝ) hq_P
      rwa [← cone_feasibleStepSet_eq_polyTangentCone hf hBeq hp] at hsub
    have hex : ∃ μ : S → ℝ, (∀ α, 0 ≤ μ α) ∧
        ∑ α : S, μ α • Pi.intCastAddMonoidHom V α.1 = q_ℝ - p_ℝ := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq_cone
      · rintro _ ⟨α, hα, rfl⟩
        let αS : S := ⟨α, (hS_iff α).mpr hα⟩
        refine ⟨Pi.single αS 1, fun β ↦ by by_cases h : β = αS <;> simp [h], ?_⟩
        rw [Finset.sum_eq_single αS (fun β _ hne ↦ by simp [Pi.single_eq_of_ne hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [αS]
      · exact ⟨0, fun _ ↦ le_rfl, by simp⟩
      · rintro x y _ _ ⟨μ₁, h1, hs1⟩ ⟨μ₂, h2, hs2⟩
        refine ⟨μ₁ + μ₂, fun α ↦ add_nonneg (h1 α) (h2 α), ?_⟩
        calc ∑ α : S, (μ₁ + μ₂) α • Pi.intCastAddMonoidHom V α.1
            = (∑ α : S, μ₁ α • Pi.intCastAddMonoidHom V α.1) +
                (∑ α : S, μ₂ α • Pi.intCastAddMonoidHom V α.1) := by
              simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          _ = x + y := by rw [hs1, hs2]
      · rintro t x _ ⟨μ, hμ, hs⟩
        refine ⟨(t : ℝ) • μ, fun α ↦ mul_nonneg t.2 (hμ α), ?_⟩
        change ∑ α : S, ((t : ℝ) * μ α) • Pi.intCastAddMonoidHom V α.1 = (t : ℝ) • x
        simp_rw [mul_smul, ← Finset.smul_sum, hs]
    obtain ⟨μ, hμ_nonneg, hμ_sum⟩ := hex
    refine ⟨μ, ?_, hμ_nonneg⟩
    ext u
    rw [hmulVec_eq]
    have hu := congrFun hμ_sum u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, q_ℝ, p_ℝ,
      Pi.intCastAddMonoidHom_apply, Pi.sub_apply, b_ℝ, b, Int.cast_sub] at hu ⊢
    exact hu
  have hbdd : BddBelow ((c_ℝ ⬝ᵥ ·) '' {μ : S → ℝ | LinearProgramming.IsPrimalFeasible A_ℝ b_ℝ μ}) :=
    ⟨0, fun _ ⟨μ, hμ, hval⟩ ↦ by
      rw [← hval]
      exact Finset.sum_nonneg fun α _ ↦ mul_nonneg (hc_nonneg α) (hμ.nonneg α)⟩
  have hopt_exists := LinearProgramming.exists_isPrimalOptimal_of_bddBelow A_ℝ b_ℝ c_ℝ hfeas hbdd
  have hopt_zero : ∀ μ : S → ℝ, LinearProgramming.IsPrimalOptimal A_ℝ b_ℝ c_ℝ μ → c_ℝ ⬝ᵥ μ = 0 := by
    intro μ hμ_opt
    have hnonneg : 0 ≤ c_ℝ ⬝ᵥ μ :=
      Finset.sum_nonneg fun α _ ↦ mul_nonneg (hc_nonneg α) (hμ_opt.isPrimalFeasible.nonneg α)
    by_contra hne0
    have hpos : 0 < c_ℝ ⬝ᵥ μ := lt_of_le_of_ne hnonneg (Ne.symm hne0)
    have hex0 : ∃ α₀ : S, 0 < c_ℝ α₀ * μ α₀ := by
      by_contra hnone
      push Not at hnone
      exact hpos.not_ge (Finset.sum_nonpos fun α _ ↦ hnone α)
    obtain ⟨α₀, hα₀_pos⟩ := hex0
    have hμ₀_pos : 0 < μ α₀ := by
      by_contra hle
      have heq0 : μ α₀ = 0 := le_antisymm (not_lt.mp hle) (hμ_opt.isPrimalFeasible.nonneg α₀)
      simp [heq0] at hα₀_pos
    have hc₀_pos : 0 < c_ℝ α₀ := by
      by_contra hle
      have heq0 : c_ℝ α₀ = 0 := le_antisymm (not_lt.mp hle) (hc_nonneg α₀)
      simp [heq0] at hα₀_pos
    have hv₀_pos : 0 < dirViolation p q α₀.1 := by
      change (0 : ℝ) < ((dirViolation p q α₀.1 : ℕ) : ℝ) at hc₀_pos
      exact_mod_cast hc₀_pos
    rw [dirViolation_eq_sum_univ] at hv₀_pos
    have hex_u : ∃ u : V, 0 < (if α₀.1 u * (q u - p u) ≤ 0 then (α₀.1 u).natAbs else 0) := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ u : V, (if α₀.1 u * (q u - p u) ≤ 0 then (α₀.1 u).natAbs else 0) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ Nat.eq_zero_of_le_zero (hnone u)
      omega
    obtain ⟨u, hu⟩ := hex_u
    split_ifs at hu with hu_le
    · have hu0 : α₀.1 u ≠ 0 := by intro h; simp [h] at hu
      have hα₀_root : α₀.1 ∈ rootStepSet V :=
        (mem_feasibleStepSet_iff.mp ((hS_iff α₀.1).mp α₀.2)).1
      have hsq₀ : (α₀.1 u : ℝ) * (α₀.1 u : ℝ) = 1 := by
        rcases (mem_rootStepSet_iff.mp hα₀_root).1 u with h | h | h
        · rw [h]; norm_num
        · exact absurd h hu0
        · rw [h]; norm_num
      have hex₁ : ∃ α₁ : S, 0 < μ α₁ ∧ α₀.1 u * α₁.1 u < 0 := by
        by_contra hnone
        push Not at hnone
        have hterm : ∀ α : S, 0 ≤ (α₀.1 u : ℝ) * ((α.1 u : ℝ) * μ α) := by
          intro α
          rcases eq_or_lt_of_le (hμ_opt.isPrimalFeasible.nonneg α) with h0 | hpos_α
          · rw [← h0, mul_zero, mul_zero]
          · have hmul : 0 ≤ α₀.1 u * α.1 u := hnone α hpos_α
            have hmul_r : 0 ≤ (α₀.1 u : ℝ) * (α.1 u : ℝ) := by exact_mod_cast hmul
            rw [← mul_assoc]
            exact mul_nonneg hmul_r hpos_α.le
        have hpos_sum : 0 < ∑ α : S, (α₀.1 u : ℝ) * ((α.1 u : ℝ) * μ α) :=
          Finset.sum_pos' (fun α _ ↦ hterm α) ⟨α₀, Finset.mem_univ α₀, by
            rw [← mul_assoc, hsq₀, one_mul]; exact hμ₀_pos⟩
        have hsum_eq : ∑ α : S, (α₀.1 u : ℝ) * ((α.1 u : ℝ) * μ α) =
            (α₀.1 u : ℝ) * (b u : ℝ) := by
          rw [← Finset.mul_sum]
          have hrow := congrFun hμ_opt.isPrimalFeasible.mulVec_eq u
          rw [hmulVec_eq] at hrow
          simp only [Pi.intCastAddMonoidHom_apply, b_ℝ] at hrow
          have hcomm : ∑ α : S, (α.1 u : ℝ) * μ α = ∑ α : S, μ α * (α.1 u : ℝ) :=
            Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
          rw [hcomm, hrow]
        have hnonpos : (α₀.1 u : ℝ) * (b u : ℝ) ≤ 0 := by
          have hint_le : ((α₀.1 u * b u : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hu_le
          simpa only [Int.cast_mul] using hint_le
        linarith
      obtain ⟨α₁, hμ₁_pos, hu₁_neg⟩ := hex₁
      have hα₀_ne_α₁ : α₀ ≠ α₁ := fun heq ↦ by
        subst heq
        nlinarith [sq_nonneg (α₀.1 u)]
      let ε : ℝ := min (μ α₀) (μ α₁)
      have hε_pos : 0 < ε := lt_min hμ₀_pos hμ₁_pos
      have hε_le0 : ε ≤ μ α₀ := min_le_left _ _
      have hε_le1 : ε ≤ μ α₁ := min_le_right _ _
      have h0_mem : α₀.1 ∈ feasibleStepSet B p := (hS_iff α₀.1).mp α₀.2
      have h1_mem : α₁.1 ∈ feasibleStepSet B p := (hS_iff α₁.1).mp α₁.2
      have hv_lt : dirViolation p q (α₀.1 + α₁.1) <
          dirViolation p q α₀.1 + dirViolation p q α₁.1 :=
        dirViolation_add_lt_of_exists_mul_neg ⟨u, hu₁_neg⟩
      rcases cancel_decompose hf hBeq hp h0_mem h1_mem ⟨u, hu₁_neg⟩ with
          hzero | hsingle | ⟨γ₁, hγ₁_mem, γ₂, hγ₂_mem, hsum_γ, hnonneg_γ⟩
      · let μ' : S → ℝ := fun α ↦ μ α - (if α = α₀ then ε else 0) - (if α = α₁ then ε else 0)
        have hμ'_nonneg : ∀ α : S, 0 ≤ μ' α := fun α ↦ by
          dsimp only [μ']
          by_cases h0eq : α = α₀
          · subst h0eq; simp [hα₀_ne_α₁, hε_le0]
          · by_cases h1eq : α = α₁
            · subst h1eq; simp [h0eq, hε_le1]
            · simp [h0eq, h1eq, hμ_opt.isPrimalFeasible.nonneg α]
        have hμ'_eq : A_ℝ *ᵥ μ' = b_ℝ := by
          ext w
          have hrow := congrFun hμ_opt.isPrimalFeasible.mulVec_eq w
          rw [hmulVec_eq] at hrow ⊢
          have hzero_w : (α₀.1 w : ℝ) + (α₁.1 w : ℝ) = 0 := by
            have := congrFun hzero w
            exact_mod_cast this
          have hdiff : ∑ α : S, μ' α * Pi.intCastAddMonoidHom V α.1 w =
              (∑ α : S, μ α * Pi.intCastAddMonoidHom V α.1 w) -
                ε * ((α₀.1 w : ℝ) + (α₁.1 w : ℝ)) := by
            simp only [μ', sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, Pi.intCastAddMonoidHom_apply]
            ring
          rw [hdiff, hzero_w, mul_zero, sub_zero, hrow]
        have hopt' := hμ_opt.le_dotProduct ⟨hμ'_eq, hμ'_nonneg⟩
        have hc_diff : c_ℝ ⬝ᵥ μ' = c_ℝ ⬝ᵥ μ - ε * (c_ℝ α₀ + c_ℝ α₁) := by
          simp only [dotProduct, μ', mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        have hv0 : dirViolation p q 0 = 0 := by simp [dirViolation_eq_sum_univ]
        rw [hzero, hv0] at hv_lt
        have hc_pos : 0 < c_ℝ α₀ + c_ℝ α₁ := by
          change (0 : ℝ) < ((dirViolation p q α₀.1 : ℕ) : ℝ) + ((dirViolation p q α₁.1 : ℕ) : ℝ)
          exact_mod_cast hv_lt
        nlinarith
      · let γ : S := ⟨α₀.1 + α₁.1, (hS_iff _).mpr hsingle⟩
        let μ' : S → ℝ := fun α ↦
          μ α - (if α = α₀ then ε else 0) - (if α = α₁ then ε else 0) + (if α = γ then ε else 0)
        have hμ'_nonneg : ∀ α : S, 0 ≤ μ' α := fun α ↦ by
          dsimp only [μ']
          have hadd : (0 : ℝ) ≤ if α = γ then ε else 0 := by split_ifs <;> linarith
          by_cases h0eq : α = α₀
          · subst h0eq
            have hbase : 0 ≤ μ α - ε := sub_nonneg.mpr hε_le0
            simp only [↓reduceIte, hα₀_ne_α₁, sub_zero]
            linarith
          · by_cases h1eq : α = α₁
            · subst h1eq
              have hbase : 0 ≤ μ α - ε := sub_nonneg.mpr hε_le1
              simp only [h0eq, ↓reduceIte, sub_zero]
              linarith
            · simp only [h0eq, h1eq, ↓reduceIte, sub_zero]
              linarith [hμ_opt.isPrimalFeasible.nonneg α]
        have hμ'_eq : A_ℝ *ᵥ μ' = b_ℝ := by
          ext w
          have hrow := congrFun hμ_opt.isPrimalFeasible.mulVec_eq w
          rw [hmulVec_eq] at hrow ⊢
          have hdiff : ∑ α : S, μ' α * Pi.intCastAddMonoidHom V α.1 w =
              (∑ α : S, μ α * Pi.intCastAddMonoidHom V α.1 w) -
                ε * ((α₀.1 w : ℝ) + (α₁.1 w : ℝ) - (γ.1 w : ℝ)) := by
            simp only [μ', add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              Pi.intCastAddMonoidHom_apply]
            ring
          have hγw : (α₀.1 w : ℝ) + (α₁.1 w : ℝ) - (γ.1 w : ℝ) = 0 := by
            simp [γ]
          rw [hdiff, hγw, mul_zero, sub_zero, hrow]
        have hopt' := hμ_opt.le_dotProduct ⟨hμ'_eq, hμ'_nonneg⟩
        have hc_diff : c_ℝ ⬝ᵥ μ' = c_ℝ ⬝ᵥ μ - ε * (c_ℝ α₀ + c_ℝ α₁ - c_ℝ γ) := by
          simp only [dotProduct, μ', mul_add, mul_sub, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
          ring
        have hc_pos : 0 < c_ℝ α₀ + c_ℝ α₁ - c_ℝ γ := by
          change (0 : ℝ) < ((dirViolation p q α₀.1 : ℕ) : ℝ) + ((dirViolation p q α₁.1 : ℕ) : ℝ) -
            ((dirViolation p q (α₀.1 + α₁.1) : ℕ) : ℝ)
          have : (dirViolation p q (α₀.1 + α₁.1) : ℝ) <
              (dirViolation p q α₀.1 : ℝ) + (dirViolation p q α₁.1 : ℝ) := by exact_mod_cast hv_lt
          linarith
        nlinarith
      · let γ₁S : S := ⟨γ₁, (hS_iff _).mpr hγ₁_mem⟩
        let γ₂S : S := ⟨γ₂, (hS_iff _).mpr hγ₂_mem⟩
        let μ' : S → ℝ := fun α ↦
          μ α - (if α = α₀ then ε else 0) - (if α = α₁ then ε else 0) +
            (if α = γ₁S then ε else 0) + (if α = γ₂S then ε else 0)
        have hμ'_nonneg : ∀ α : S, 0 ≤ μ' α := fun α ↦ by
          dsimp only [μ']
          have hadd1 : (0 : ℝ) ≤ if α = γ₁S then ε else 0 := by split_ifs <;> linarith
          have hadd2 : (0 : ℝ) ≤ if α = γ₂S then ε else 0 := by split_ifs <;> linarith
          by_cases h0eq : α = α₀
          · subst h0eq
            have hbase : 0 ≤ μ α - ε := sub_nonneg.mpr hε_le0
            simp only [↓reduceIte, hα₀_ne_α₁, sub_zero]
            linarith
          · by_cases h1eq : α = α₁
            · subst h1eq
              have hbase : 0 ≤ μ α - ε := sub_nonneg.mpr hε_le1
              simp only [h0eq, ↓reduceIte, sub_zero]
              linarith
            · simp only [h0eq, h1eq, ↓reduceIte, sub_zero]
              linarith [hμ_opt.isPrimalFeasible.nonneg α]
        have hμ'_eq : A_ℝ *ᵥ μ' = b_ℝ := by
          ext w
          have hrow := congrFun hμ_opt.isPrimalFeasible.mulVec_eq w
          rw [hmulVec_eq] at hrow ⊢
          have hdiff : ∑ α : S, μ' α * Pi.intCastAddMonoidHom V α.1 w =
              (∑ α : S, μ α * Pi.intCastAddMonoidHom V α.1 w) -
                ε * ((α₀.1 w : ℝ) + (α₁.1 w : ℝ) - (γ₁S.1 w : ℝ) - (γ₂S.1 w : ℝ)) := by
            simp only [μ', add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              Pi.intCastAddMonoidHom_apply]
            ring
          have hγw : (α₀.1 w : ℝ) + (α₁.1 w : ℝ) - (γ₁S.1 w : ℝ) - (γ₂S.1 w : ℝ) = 0 := by
            have hw := congrFun hsum_γ w
            have hw_r : (α₀.1 w : ℝ) + (α₁.1 w : ℝ) = (γ₁ w : ℝ) + (γ₂ w : ℝ) := by
              exact_mod_cast hw
            simp only [γ₁S, γ₂S]
            linarith
          rw [hdiff, hγw, mul_zero, sub_zero, hrow]
        have hopt' := hμ_opt.le_dotProduct ⟨hμ'_eq, hμ'_nonneg⟩
        have hc_diff : c_ℝ ⬝ᵥ μ' = c_ℝ ⬝ᵥ μ - ε * (c_ℝ α₀ + c_ℝ α₁ - c_ℝ γ₁S - c_ℝ γ₂S) := by
          simp only [dotProduct, μ', mul_add, mul_sub, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
          ring
        have hv_eq := dirViolation_add_eq_of_forall_mul_nonneg (p := p) (q := q) hnonneg_γ
        have hc_pos : 0 < c_ℝ α₀ + c_ℝ α₁ - c_ℝ γ₁S - c_ℝ γ₂S := by
          change (0 : ℝ) < ((dirViolation p q α₀.1 : ℕ) : ℝ) + ((dirViolation p q α₁.1 : ℕ) : ℝ) -
            ((dirViolation p q γ₁ : ℕ) : ℝ) - ((dirViolation p q γ₂ : ℕ) : ℝ)
          have h1 : (dirViolation p q γ₁ : ℝ) + (dirViolation p q γ₂ : ℝ) =
              (dirViolation p q (α₀.1 + α₁.1) : ℝ) := by exact_mod_cast hsum_γ ▸ hv_eq.symm
          have h2 : (dirViolation p q (α₀.1 + α₁.1) : ℝ) <
              (dirViolation p q α₀.1 : ℝ) + (dirViolation p q α₁.1 : ℝ) := by exact_mod_cast hv_lt
          linarith
        nlinarith
    · simp at hu
  obtain ⟨μ, hμ_half, hμ_opt⟩ :=
    exists_halfIntegral_isPrimalOptimal_of_isBidirectedMatrix hA_bidir b c hopt_exists
  have hcμ0 : c_ℝ ⬝ᵥ μ = 0 := hopt_zero μ hμ_opt
  have hsupp_dir : ∀ α : S, 0 < μ α → α.1 ∈ feasibleDirStepSet B p q := by
    intro α hα_pos
    have hterm_eq0 : c_ℝ α * μ α = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun β _ ↦
        mul_nonneg (hc_nonneg β) (hμ_opt.isPrimalFeasible.nonneg β)).mp hcμ0 α (Finset.mem_univ α)
    have hcα0 : c_ℝ α = 0 := (mul_eq_zero.mp hterm_eq0).resolve_right hα_pos.ne'
    have hvα0 : dirViolation p q α.1 = 0 := by
      change ((dirViolation p q α.1 : ℕ) : ℝ) = 0 at hcα0
      exact_mod_cast hcα0
    exact (dirViolation_eq_zero_iff_mem_feasibleDirStepSet ((hS_iff α.1).mp α.2)).mp hvα0
  have hex_nat : ∀ α : S, ∃ m : ℕ, μ α = (m : ℝ) / 2 := fun α ↦ by
    obtain ⟨z, hz⟩ := hμ_half α
    have hz_nonneg : 0 ≤ z := by
      have : (0 : ℝ) ≤ (z : ℝ) / 2 := hz ▸ hμ_opt.isPrimalFeasible.nonneg α
      exact_mod_cast (by linarith : (0 : ℝ) ≤ (z : ℝ))
    refine ⟨z.toNat, ?_⟩
    rw [hz, ← Int.cast_natCast z.toNat, Int.toNat_of_nonneg hz_nonneg]
  choose m hm using hex_nat
  have hm_sum : 2 • p + ∑ α : S, (m α : ℤ) • α.1 = 2 • q := by
    ext u
    have hrow := congrFun hμ_opt.isPrimalFeasible.mulVec_eq u
    rw [hmulVec_eq] at hrow
    have hreal : (∑ α : S, ((m α : ℤ) : ℝ) * (α.1 u : ℝ)) = (2 : ℝ) * ((q u - p u : ℤ) : ℝ) := by
      calc ∑ α : S, ((m α : ℤ) : ℝ) * (α.1 u : ℝ)
          = ∑ α : S, 2 * (μ α * (α.1 u : ℝ)) :=
            Finset.sum_congr rfl fun α _ ↦ by rw [hm α]; push_cast; ring
        _ = 2 * ∑ α : S, μ α * Pi.intCastAddMonoidHom V α.1 u := by
            rw [← Finset.mul_sum]; rfl
        _ = 2 * (b u : ℝ) := by rw [hrow]
        _ = 2 * ((q u - p u : ℤ) : ℝ) := by simp [b]
    have hint : ∑ α : S, (m α : ℤ) * α.1 u = 2 * (q u - p u) := by exact_mod_cast hreal
    simp only [Pi.add_apply, two_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  let ι := Σ α : S, Fin (m α)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i ↦ (e i).1.1, fun i ↦ ?_, ?_⟩
  · have hm_pos : 0 < m (e i).1 := Nat.pos_of_ne_zero fun hm0 ↦ by
      have hfin := (e i).2
      rw [hm0] at hfin
      exact Fin.elim0 hfin
    have hμ_pos : 0 < μ (e i).1 := by
      rw [hm (e i).1]
      exact div_pos (Nat.cast_pos.mpr hm_pos) two_pos
    exact hsupp_dir (e i).1 hμ_pos
  · have hsum_eq : ∑ i : Fin (Fintype.card ι), (e i).1.1 = ∑ α : S, (m α : ℤ) • α.1 := by
      calc ∑ i : Fin (Fintype.card ι), (e i).1.1
          = ∑ x : ι, x.1.1 := Fintype.sum_equiv e _ _ fun _ ↦ rfl
        _ = ∑ α : S, ∑ _ : Fin (m α), α.1 := Fintype.sum_sigma (f := fun x : ι ↦ x.1.1)
        _ = ∑ α : S, (m α : ℤ) • α.1 :=
            Finset.sum_congr rfl fun α _ ↦ by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq, hm_sum]

/-- `(BS-EXC)` corollary: every BS-convex set satisfies `(Δ-EXC)`. -/
theorem IsBSConvexSet.hasDeltaExchange {B : Set (V → ℤ)} (hB : IsBSConvexSet B) :
    HasDeltaExchange B :=
  hB.hasBSExchange.hasDeltaExchange

/-- Every BS-convex set is a jump system. -/
theorem IsBSConvexSet.isJumpSystem {B : Set (V → ℤ)} (hB : IsBSConvexSet B) :
    IsJumpSystem B :=
  hB.hasDeltaExchange.isJumpSystem

/-- For any integral bisubmodular function `f : (V → SignType) → WithTop ℤ`, the set of integer
points `P(f) ∩ ℤ^V` is a BS-convex set. -/
theorem IsIntBisubmodular.isBSConvexSet_polyhedron {f : (V → SignType) → WithTop ℤ}
    (hf : IsIntBisubmodular f) :
    IsBSConvexSet {p : V → ℤ | Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f} :=
  ⟨exists_mem_intBisubmodularPolyhedron hf, f, hf, rfl⟩

/-- For any integral bisubmodular function `f : (V → SignType) → WithTop ℤ`, the corresponding
BS-convex set `P(f) ∩ ℤ^V` is a jump system. -/
theorem IsIntBisubmodular.isJumpSystem_polyhedron_inter_intPoints
    {f : (V → SignType) → WithTop ℤ} (hf : IsIntBisubmodular f) :
    IsJumpSystem {p : V → ℤ | Pi.intCastAddMonoidHom V p ∈ intBisubmodularPolyhedron f} :=
  hf.isBSConvexSet_polyhedron.isJumpSystem

end BSConvexToBSExchange

end Papers.arxiv_2303_06320
