module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Breuillard, "An exposition of
   Jordan's original proof of his theorem on finite subgroups of $\GL_n(\C)$", arXiv:2305.00722,
   https://arxiv.org/abs/2305.00722. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00722.SO3Subgroups
public import Papers.arxiv_2305_00722.SO3Icosahedral

import Mathlib.Algebra.BigOperators.Field

/-!
# Klein's Classification of Finite Subgroups of $\mathrm{SO}_3(\mathbb{R})$

This module formalizes the master classification theorem of Section 5 of Emmanuel Breuillard's
`arXiv:2305.00722`: assembling the orbit-type decomposition from `SO3Axes`, the Diophantine
solutions and non-icosahedral identifications from `SO3Diophantine`, the icosahedral $A_5$
identification from `SO3Icosahedral`, and the canonical subgroups from `SO3Subgroups` to prove that
every finite subgroup $G \le \mathrm{SO}_3(\mathbb{R})$ is $\mathrm{SO}_3(\mathbb{R})$-conjugate to
`t.subgroup` and abstractly isomorphic to `t.Carrier` for some `t : SO3FiniteType`.

## Main declarations

- `so3_finite_subgroup_classification`: every finite subgroup $G \le \mathrm{SO}_3(\mathbb{R})$ is
  conjugate in $\mathrm{SO}_3(\mathbb{R})$ to `t.subgroup` and isomorphic to `t.Carrier` for some
  `t : SO3FiniteType`.
- `so3_finite_subgroup_order_or_cyclic_dihedral`: direct corollary classifying any finite subgroup
  of $\mathrm{SO}_3(\mathbb{R})$ as cyclic, dihedral, or of cardinality $12$, $24$, or $60$.

## Source correspondence

- `main.tex` (`\label{sec5}`, lines 496–548).
-/

public section

namespace Papers.arxiv_2305_00722

open scoped BigOperators Matrix Papers.arxiv_2305_00722

/-! ### Section 1: Orbit-Type Rational Equation Helpers -/

private lemma exists_sorted_triple_of_three {α : Type*} (u₀ u₁ u₂ : α) (val : α → ℕ)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂) :
    ∃ w₁ w₂ w₃ : α, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧ val w₁ ≤ val w₂ ∧ val w₂ ≤ val w₃ ∧
      (1 / (val w₁ : ℚ)) + (1 / (val w₂ : ℚ)) + (1 / (val w₃ : ℚ)) =
      (1 / (val u₀ : ℚ)) + (1 / (val u₁ : ℚ)) + (1 / (val u₂ : ℚ)) := by
  by_cases a01 : val u₀ ≤ val u₁ <;> by_cases a12 : val u₁ ≤ val u₂
  · exact ⟨u₀, u₁, u₂, h01, h02, h12, a01, a12, rfl⟩
  · by_cases a02 : val u₀ ≤ val u₂
    · exact ⟨u₀, u₂, u₁, h02, h01, h12.symm, a02, by omega, by ring⟩
    · exact ⟨u₂, u₀, u₁, h02.symm, h12.symm, h01, by omega, a01, by ring⟩
  · by_cases a02 : val u₀ ≤ val u₂
    · exact ⟨u₁, u₀, u₂, h01.symm, h12, h02, by omega, a02, by ring⟩
    · exact ⟨u₁, u₂, u₀, h12, h01.symm, h02.symm, by omega, by omega, by ring⟩
  · exact ⟨u₂, u₁, u₀, h12.symm, h02.symm, h01.symm, by omega, by omega, by ring⟩

private lemma klein_orbit_rational_eq (G : Subgroup SO3) [Finite G] {r₀ s₀ : ℕ}
    (e₁ : {c : Quotient (MulAction.orbitRel G (axisSet G)) //
      (axisFixSubgroup G c.out.1).relIndex (axisStabilizer G c.out.1) = 1} ≃ Fin r₀)
    (e₂ : {c : Quotient (MulAction.orbitRel G (axisSet G)) //
      (axisFixSubgroup G c.out.1).relIndex (axisStabilizer G c.out.1) = 2} ≃ Fin s₀)
    (f₁ f₂ : ℕ → ℕ)
    (hf₁_eq : ∀ (i : ℕ) (hi : i < r₀),
      f₁ i = Nat.card (axisFixSubgroup G (e₁.symm ⟨i, hi⟩).1.out.1))
    (hf₂_eq : ∀ (j : ℕ) (hj : j < s₀),
      f₂ j = Nat.card (axisFixSubgroup G (e₂.symm ⟨j, hj⟩).1.out.1)) :
    (1 : ℚ) = 1 / (Nat.card G : ℚ) +
      ∑ i ∈ Finset.range r₀, (1 - 1 / (f₁ i : ℚ)) +
      (1 / 2 : ℚ) * ∑ j ∈ Finset.range s₀, (1 - 1 / (f₂ j : ℚ)) := by
  classical
  let Ω := Quotient (MulAction.orbitRel G (axisSet G))
  let Ω₁ := {c : Ω // (axisFixSubgroup G c.out.1).relIndex (axisStabilizer G c.out.1) = 1}
  let Ω₂ := {c : Ω // (axisFixSubgroup G c.out.1).relIndex (axisStabilizer G c.out.1) = 2}
  let _ : Fintype G := Fintype.ofFinite G
  let fn : Ω → ℕ := fun c => (Nat.card G / Nat.card (axisStabilizer G c.out.1)) *
    (Nat.card (axisFixSubgroup G c.out.1) - 1)
  have horb_nat : Nat.card G = 1 + ∑ c : Ω₁, fn c.1 + ∑ c : Ω₂, fn c.1 := by
    conv_lhs => rw [card_eq_orbit_sum G]
    rw [add_assoc, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun c : Ω => (axisFixSubgroup G c.out.1).relIndex (axisStabilizer G c.out.1) = 1)]
    congr 2
    · exact Finset.sum_bij (fun c hc => (⟨c, (Finset.mem_filter.mp hc).2⟩ : Ω₁))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩) fun _ _ => rfl
    · exact Finset.sum_bij (fun c hc => (⟨c, by
          have h := relIndex_axisFixSubgroup_axisStabilizer G c.out.1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
          exact h.resolve_left (Finset.mem_filter.mp hc).2⟩ : Ω₂))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩) fun _ _ => rfl
  have hcast_sum : ∀ {k m : ℕ}, (k = 1 ∨ k = 2) →
      ∀ (e : {c : Ω // (axisFixSubgroup G c.out.1).relIndex (axisStabilizer G c.out.1) = k}
        ≃ Fin m) (f : ℕ → ℕ),
      (∀ (i : ℕ) (hi : i < m), f i = Nat.card (axisFixSubgroup G (e.symm ⟨i, hi⟩).1.out.1)) →
      ((∑ c : {c : Ω //
          (axisFixSubgroup G c.out.1).relIndex (axisStabilizer G c.out.1) = k}, fn c.1 : ℕ) : ℚ) =
        ∑ i ∈ Finset.range m, ((Nat.card G : ℚ) / ((k : ℚ) * (f i : ℚ))) * ((f i : ℚ) - 1) := by
    intro k m hk e f hf
    rw [Finset.sum_range, Nat.cast_sum, ← Equiv.sum_comp e (fun i : Fin m =>
      ((Nat.card G : ℚ) / ((k : ℚ) * (f i : ℚ))) * ((f i : ℚ) - 1))]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hstab := card_axisStabilizer_eq_of_relIndex c.2
    have hpos : (0 : ℚ) < Nat.card (axisFixSubgroup G c.1.out.1) := Nat.cast_pos.mpr Nat.card_pos
    have hk_pos : (0 : ℚ) < k := by rcases hk with rfl | rfl <;> norm_num
    rw [Nat.cast_mul, Nat.cast_div (Subgroup.card_subgroup_dvd_card _)
      (by rw [hstab, Nat.cast_mul]; positivity), Nat.cast_sub Nat.card_pos, hstab,
      hf (e c).1 (e c).2, Equiv.symm_apply_apply, Nat.cast_mul, Nat.cast_one]
  have hcast := congr_arg (Nat.cast (R := ℚ)) horb_nat
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, hcast_sum (Or.inl rfl) e₁ f₁ hf₁_eq,
    hcast_sum (Or.inr rfl) e₂ f₂ hf₂_eq] at hcast
  have hdiv := congr_arg (fun z : ℚ => z / (Nat.card G : ℚ)) hcast
  rw [div_self (Nat.cast_pos.mpr Nat.card_pos).ne', add_div, add_div, Finset.sum_div,
    Finset.sum_div] at hdiv
  conv_lhs => rw [hdiv]
  rw [Finset.mul_sum]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun i hi => by
      have : (0 : ℚ) < f₁ i :=
        (hf₁_eq i (Finset.mem_range.mp hi)) ▸ Nat.cast_pos.mpr Nat.card_pos
      simp only [Nat.cast_one, one_mul]; field_simp
  · exact Finset.sum_congr rfl fun j hj => by
      have : (0 : ℚ) < f₂ j :=
        (hf₂_eq j (Finset.mem_range.mp hj)) ▸ Nat.cast_pos.mpr Nat.card_pos
      simp only [Nat.cast_ofNat]; field_simp

/-! ### Section 2: Geometric Conjugation & Subgroup Recognition Helpers -/

private lemma rotZ_val (θ : ℝ) :
    (rotZ θ).1 = !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] := rfl
private lemma flipX_val : flipX.1 = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := rfl
private lemma octRotZ_val : octRotZ.1 = !![0, -1, 0; 1, 0, 0; 0, 0, 1] := rfl
private lemma octCycle_val : octCycle.1 = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := rfl
private lemma octFlipZ_val : octFlipZ.1 = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
  change (octRotZ ^ 2).1 = _; rw [sq, Submonoid.coe_mul, octRotZ_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
private lemma icoPhi_def : icoPhi = (1 + Real.sqrt 5) / 2 := rfl
private lemma icoPsi_def : icoPsi = (1 - Real.sqrt 5) / 2 := rfl
private lemma icoRot3_val : icoRot3.1 = !![-1 / 2, icoPhi / 2, icoPsi / 2;
    -icoPhi / 2, icoPsi / 2, 1 / 2; -icoPsi / 2, 1 / 2, icoPhi / 2] := rfl
private lemma closure_pair_le_iff (a b : SO3) (K : Subgroup SO3) :
    Subgroup.closure ({a, b} : Set SO3) ≤ K ↔ a ∈ K ∧ b ∈ K := by
  rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]; rfl
private lemma dihedralSO3_le_iff {m : ℕ} {hm : 2 ≤ m} {K : Subgroup SO3} :
    dihedralSO3 m hm ≤ K ↔ rotZ (2 * Real.pi / m) ∈ K ∧ flipX ∈ K := closure_pair_le_iff _ _ K
private lemma tetrahedralSO3_le_iff {K : Subgroup SO3} :
    tetrahedralSO3 ≤ K ↔ octFlipZ ∈ K ∧ octCycle ∈ K := closure_pair_le_iff _ _ K
private lemma octahedralSO3_le_iff {K : Subgroup SO3} :
    octahedralSO3 ≤ K ↔ octRotZ ∈ K ∧ octCycle ∈ K := closure_pair_le_iff _ _ K
private lemma icosahedralSO3_le_iff {K : Subgroup SO3} :
    icosahedralSO3 ≤ K ↔ octFlipZ ∈ K ∧ icoRot3 ∈ K := closure_pair_le_iff _ _ K
private lemma mem_tetrahedralSO3_gens : octFlipZ ∈ tetrahedralSO3 ∧ octCycle ∈ tetrahedralSO3 :=
  tetrahedralSO3_le_iff.mp le_rfl
private lemma mem_octahedralSO3_gens : octRotZ ∈ octahedralSO3 ∧ octCycle ∈ octahedralSO3 :=
  octahedralSO3_le_iff.mp le_rfl
private lemma subgroup_cyclic (m : ℕ) (hm : 1 ≤ m) :
    (SO3FiniteType.cyclic m hm).subgroup = cyclicSO3 m hm := rfl
private lemma order_platonic : SO3FiniteType.tetrahedral.order = 12 ∧
    SO3FiniteType.octahedral.order = 24 ∧ SO3FiniteType.icosahedral.order = 60 := ⟨rfl, rfl, rfl⟩

private lemma map_conj_map_conj (G : Subgroup SO3) (P₁ P₂ : SO3) :
    (G.map (MulAut.conj P₁).toMonoidHom).map (MulAut.conj P₂).toMonoidHom =
      G.map (MulAut.conj (P₂ * P₁)).toMonoidHom := by
  rw [Subgroup.map_map]; congr 1; ext g; simp [mul_assoc]

private lemma finite_map_conj (G : Subgroup SO3) [Finite G] (P : SO3) :
    Finite (G.map (MulAut.conj P).toMonoidHom) :=
  Finite.of_equiv G (Subgroup.equivMapOfInjective G _ (MulAut.conj P).injective).toEquiv

private lemma nat_card_map_conj (G : Subgroup SO3) (P : SO3) :
    Nat.card (G.map (MulAut.conj P).toMonoidHom) = Nat.card G :=
  (Nat.card_congr (Subgroup.equivMapOfInjective G _ (MulAut.conj P).injective).toEquiv).symm

private lemma so3_mulVec_dotProduct (g : SO3) (u v : Fin 3 → ℝ) :
    (g.1 *ᵥ u) ⬝ᵥ (g.1 *ᵥ v) = u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    so3_mul_transpose, Matrix.one_mulVec]

private lemma so3_inv_conj_mulVec_smul (Q g : SO3) {e v : Fin 3 → ℝ} {c : ℝ}
    (hQe : Q.1 *ᵥ e = v) (hg : g.1 *ᵥ v = c • v) : (Q⁻¹ * g * Q).1 *ᵥ e = c • e := by
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hQe, hg, Matrix.mulVec_smul]
  congr 1; rw [← hQe, Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
    OneMemClass.coe_one, Matrix.one_mulVec]

private lemma so3_conj_mulVec_fix {Q s : SO3} {v : Fin 3 → ℝ} (hs : s.1 *ᵥ v = v) :
    (Q * s * Q⁻¹).1 *ᵥ (Q.1 *ᵥ v) = Q.1 *ᵥ v := by
  rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_assoc, inv_mul_cancel, mul_one,
    Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hs]

private lemma cross3_unit_orth (u b : Fin 3 → ℝ)
    (hu : u ⬝ᵥ u = 1) (hb : b ⬝ᵥ b = 1) (hub : u ⬝ᵥ b = 0) :
    cross3 u b ⬝ᵥ cross3 u b = 1 ∧ b ⬝ᵥ cross3 u b = 0 ∧ cross3 b (cross3 u b) = u := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hu
  have hb' : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hb
  have hub' : u 0 * b 0 + u 1 * b 1 + u 2 * b 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hub
  have hc : cross3 u b 0 = u 1 * b 2 - u 2 * b 1 ∧ cross3 u b 1 = u 2 * b 0 - u 0 * b 2 ∧
      cross3 u b 2 = u 0 * b 1 - u 1 * b 0 := by rw [cross3_eq]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_three, hc.1, hc.2.1, hc.2.2]
    linear_combination hb' * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) + hu' -
      hub' * (u 0 * b 0 + u 1 * b 1 + u 2 * b 2)
  · simp only [dotProduct, Fin.sum_univ_three, hc.1, hc.2.1, hc.2.2]; ring
  · ext i; rw [cross3_eq]; fin_cases i <;> dsimp
    · rw [hc.2.1, hc.2.2]; linear_combination u 0 * hb' - b 0 * hub'
    · rw [hc.1, hc.2.2]; linear_combination u 1 * hb' - b 1 * hub'
    · rw [hc.1, hc.2.1]; linear_combination u 2 * hb' - b 2 * hub'

private lemma smul_axis_mulVec_eq_self_or_neg {g : SO3} {x : RotationAxis}
    (hg : g • x = x) {u : Fin 3 → ℝ} (hu : u ∈ x.1) : g.1 *ᵥ u = u ∨ g.1 *ᵥ u = -u := by
  by_cases hu0 : u = 0; · left; simp [hu0]
  have hspan : Submodule.span ℝ ({u} : Set (Fin 3 → ℝ)) = x.1 :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))
      (by rw [finrank_span_singleton hu0, x.2])
  have hmem : g.1 *ᵥ u ∈ (g • x).1 := ⟨u, hu, rfl⟩
  rw [hg, ← hspan] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hdot_pos : 0 < u ⬝ᵥ u := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu0
    have hsq : 0 < u i ^ 2 := sq_pos_iff.mpr hi
    fin_cases i <;> dsimp at hsq <;> simp only [dotProduct, Fin.sum_univ_three] <;>
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have hnorm : c ^ 2 * (u ⬝ᵥ u) = u ⬝ᵥ u := by
    have h1 := so3_mulVec_dotProduct g u u
    rw [← hc, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1; linarith
  rcases sq_eq_one_iff.mp (mul_right_cancel₀ hdot_pos.ne' (by linarith)) with rfl | rfl <;>
    [left; right] <;> simpa using hc.symm

private lemma neg_mulVec_of_not_mem_axisFix {G : Subgroup SO3} {x : RotationAxis} {g : G}
    (hstab : g ∈ axisStabilizer G x) (hnot : g ∉ axisFixSubgroup G x)
    {u : Fin 3 → ℝ} (hu : u ∈ x.1) (hu0 : u ≠ 0) : (g : SO3).1 *ᵥ u = -u := by
  refine (smul_axis_mulVec_eq_self_or_neg (mem_axisStabilizer_iff.mp hstab) hu).resolve_left
    fun heq => hnot (mem_axisFixSubgroup_iff.mpr fun v hv => ?_)
  have hspan : Submodule.span ℝ ({u} : Set (Fin 3 → ℝ)) = x.1 :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))
      (by rw [finrank_span_singleton hu0, x.2])
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hv); rw [Matrix.mulVec_smul, heq]

private lemma rotZ_zpow (θ : ℝ) (k : ℤ) : rotZ θ ^ k = rotZ ((k : ℝ) * θ) := by
  cases k with
  | ofNat n => simpa using rotZ_pow θ n
  | negSucc n =>
    rw [zpow_negSucc, rotZ_pow, rotZ_inv, Int.cast_negSucc]; congr 1; push_cast; ring

private lemma eq_cyclicSO3_of_mulVec_e2 (K : Subgroup SO3) [Finite K] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Nat.card K = m) (hfix : ∀ h ∈ K, h.1 *ᵥ Pi.single 2 1 = Pi.single 2 1) :
    K = cyclicSO3 m hm := by
  have : Fintype K := Fintype.ofFinite K
  have hle : K ≤ cyclicSO3 m hm := fun h hh => by
    obtain ⟨θ, rfl⟩ := so3_eq_rotZ_of_mulVec_e2 (hfix h hh)
    have hpow : (⟨rotZ θ, hh⟩ : K) ^ m = 1 := by
      have hc := @pow_card_eq_one K _ _ ⟨rotZ θ, hh⟩
      rwa [← Nat.card_eq_fintype_card, hcard] at hc
    have hcos : Real.cos ((m : ℝ) * θ) = 1 := by
      have h1 : rotZ ((m : ℝ) * θ) = 1 := by rw [← rotZ_pow]; exact congr_arg Subtype.val hpow
      simpa [rotZ_val] using congr_arg (fun A : SO3 => A.1 0 0) h1
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos
    have hθ : θ = (k : ℝ) * (2 * Real.pi / m) := by
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      field_simp; linarith [hk]
    rw [hθ, ← rotZ_zpow]; exact ⟨k, rfl⟩
  have := finite_cyclicSO3 m hm
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [nat_card_cyclicSO3 m hm, hcard])

private lemma so3_eq_diag_of_mulVec01 {g : SO3} {c₀ c₁ : ℝ}
    (hc₀ : c₀ ^ 2 = 1) (hc₁ : c₁ ^ 2 = 1)
    (h0 : g.1 *ᵥ Pi.single 0 1 = c₀ • Pi.single 0 1)
    (h1 : g.1 *ᵥ Pi.single 1 1 = c₁ • Pi.single 1 1) :
    g.1 = !![c₀, 0, 0; 0, c₁, 0; 0, 0, c₀ * c₁] := by
  have hcol : ∀ (j : Fin 3) (c : ℝ), g.1 *ᵥ Pi.single j 1 = c • Pi.single j 1 →
      ∀ i, g.1 i j = if i = j then c else 0 := fun j c hj i => by
    rw [show g.1 i j = (g.1 *ᵥ Pi.single j 1) i by simp [Matrix.mulVec_single], hj]
    simp [Pi.single_apply, eq_comm]
  have ha := hcol 0 c₀ h0; have hb := hcol 1 c₁ h1
  have ho02 : c₀ * g.1 0 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, ha 0, ha 1, ha 2] using
      congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) (so3_mul_transpose g)
  have ho12 : c₁ * g.1 1 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, hb 0, hb 1, hb 2] using
      congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) (so3_mul_transpose g)
  have h02 : g.1 0 2 = 0 := by linear_combination -g.1 0 2 * hc₀ + c₀ * ho02
  have h12 : g.1 1 2 = 0 := by linear_combination -g.1 1 2 * hc₁ + c₁ * ho12
  have hdet : c₀ * c₁ * g.1 2 2 = 1 := by
    have h := (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).2
    simp only [Matrix.det_fin_three, ha 0, ha 1, ha 2, hb 0, hb 1, hb 2, h02, h12] at h
    norm_num at h ⊢; linarith
  have h22 : g.1 2 2 = c₀ * c₁ := by
    linear_combination (c₀ * c₁) * hdet - c₁ ^ 2 * g.1 2 2 * hc₀ - g.1 2 2 * hc₁
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha 0, ha 1, ha 2, hb 0, hb 1, hb 2, h02, h12, h22]

/-! ### Section 3: Cyclic and Dihedral Conjugacy -/

private lemma cyclic_conjugacy (G : Subgroup SO3) [Finite G] (hG : 2 ≤ Nat.card G)
    (x₀ : axisSet G) (hx₀ : Nat.card (axisFixSubgroup G x₀.1) = Nat.card G) :
    ∃ P : SO3, G.map (MulAut.conj P).toMonoidHom = cyclicSO3 (Nat.card G) (by omega) := by
  have htop : axisFixSubgroup G x₀.1 = ⊤ := Subgroup.eq_top_of_card_eq _ hx₀
  obtain ⟨u, hu_mem, hu_norm⟩ := unitVecOfAxis x₀.1
  obtain ⟨b, hb_norm, hub_orth⟩ := exists_unit_orth u hu_norm
  obtain ⟨hc_norm, hbc_orth, hbc_cross⟩ := cross3_unit_orth u b hu_norm hb_norm hub_orth
  let Q := so3OfUnitPair b (cross3 u b) hb_norm hc_norm hbc_orth
  have := finite_map_conj G Q⁻¹
  refine ⟨Q⁻¹, eq_cyclicSO3_of_mulVec_e2 _ (by omega) (nat_card_map_conj G Q⁻¹) ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hg_fix : g.1 *ᵥ u = u := by
    simpa using mem_axisFixSubgroup_iff.mp (htop ▸ trivial : ⟨g, hg⟩ ∈ _) u hu_mem
  rw [show (MulAut.conj Q⁻¹).toMonoidHom g = Q⁻¹ * g * Q from by simp]
  simpa only [one_smul] using so3_inv_conj_mulVec_smul Q g (c := 1)
    (by rw [so3OfUnitPair_mulVec_e2, hbc_cross]) (by simpa only [one_smul] using hg_fix)

private lemma dihedral_conjugacy (G : Subgroup SO3) [Finite G] {m : ℕ} (hm : 2 ≤ m)
    (hcard : Nat.card G = 2 * m) (x₀ : axisSet G)
    (hx₀_idx : (axisFixSubgroup G x₀.1).relIndex (axisStabilizer G x₀.1) = 2)
    (hx₀_card : Nat.card (axisFixSubgroup G x₀.1) = m) :
    ∃ P : SO3, G.map (MulAut.conj P).toMonoidHom = dihedralSO3 m hm := by
  have hstab_top : axisStabilizer G x₀.1 = ⊤ := Subgroup.eq_top_of_card_eq _
    (by rw [card_axisStabilizer_eq_of_relIndex hx₀_idx, hx₀_card, hcard])
  obtain ⟨σ, hσ_not⟩ : ∃ σ : G, σ ∉ axisFixSubgroup G x₀.1 := by
    by_contra hall; push Not at hall
    have h1 : axisFixSubgroup G x₀.1 = ⊤ := eq_top_iff.mpr fun g _ => hall g
    rw [h1, Subgroup.card_top] at hx₀_card; omega
  have hσ_ne1 : (σ : SO3) ≠ 1 :=
    fun h1 => hσ_not ((Subtype.ext h1 : σ = 1) ▸ (axisFixSubgroup G x₀.1).one_mem)
  obtain ⟨u, hu_mem, hu_norm⟩ := unitVecOfAxis x₀.1
  have hσ_u : (σ : SO3).1 *ᵥ u = -u := neg_mulVec_of_not_mem_axisFix (hstab_top ▸ trivial)
    hσ_not hu_mem (fun h0 => by simp [h0] at hu_norm)
  obtain ⟨e₀, he₀_mem, he₀_norm⟩ := unitVecOfAxis (rotationAxis hσ_ne1)
  have hσ_e₀ : (σ : SO3).1 *ᵥ e₀ = e₀ := (mem_rotationAxis_iff hσ_ne1 e₀).mp he₀_mem
  have he₀u : e₀ ⬝ᵥ u = 0 := by
    have := (so3_mulVec_dotProduct σ e₀ u).symm; rw [hσ_e₀, hσ_u, dotProduct_neg] at this; linarith
  obtain ⟨hc_norm, he₀c_orth, he₀c_cross⟩ :=
    cross3_unit_orth u e₀ hu_norm he₀_norm (by rwa [dotProduct_comm])
  let Q := so3OfUnitPair e₀ (cross3 u e₀) he₀_norm hc_norm he₀c_orth
  have hQ_e2 : Q.1 *ᵥ Pi.single 2 1 = u := by rw [so3OfUnitPair_mulVec_e2, he₀c_cross]
  let P := Q⁻¹; let G' := G.map (MulAut.conj P).toMonoidHom; have := finite_map_conj G P
  have hflipX_mem : flipX ∈ G' := ⟨σ.1, σ.2, so3_eq_flipX_of_mulVec
    (by
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      simpa only [one_smul] using so3_inv_conj_mulVec_smul Q σ.1 (c := 1)
        (so3OfUnitPair_mulVec_e0 e₀ _ he₀_norm hc_norm he₀c_orth)
        (by simpa only [one_smul] using hσ_e₀))
    (by
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      simpa only [neg_smul, one_smul] using so3_inv_conj_mulVec_smul Q σ.1 (c := -1) hQ_e2
        (by simpa only [neg_smul, one_smul] using hσ_u))⟩
  let K := ((axisFixSubgroup G x₀.1).map G.subtype).map (MulAut.conj P).toMonoidHom
  have hK_le : K ≤ G' := by rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩; exact ⟨a.1, a.2, rfl⟩
  have := Finite.of_injective (Subgroup.inclusion hK_le) (Subgroup.inclusion_injective hK_le)
  have hK_eq : K = cyclicSO3 m (by omega) := eq_cyclicSO3_of_mulVec_e2 K (by omega) (by
    rw [nat_card_map_conj,
      (Nat.card_congr (Subgroup.equivMapOfInjective _ G.subtype G.subtype_injective).toEquiv).symm,
      hx₀_card]) (by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have ha_fix : a.1.1 *ᵥ u = u := by simpa using mem_axisFixSubgroup_iff.mp ha u hu_mem
    rw [show (MulAut.conj P).toMonoidHom (G.subtype a) = Q⁻¹ * a.1.1 * Q from by simp [P]]
    simpa only [Submonoid.coe_mul, one_smul] using so3_inv_conj_mulVec_smul Q a.1 (c := 1) hQ_e2
      (by simpa only [one_smul] using ha_fix))
  have hle : dihedralSO3 m hm ≤ G' := dihedralSO3_le_iff.mpr
    ⟨hK_le (hK_eq ▸ Subgroup.mem_zpowers (rotZ (2 * Real.pi / m))), hflipX_mem⟩
  exact ⟨P, (Subgroup.eq_of_le_of_card_ge hle
    (by rw [nat_card_map_conj, hcard]; exact nat_card_dihedralSO3_ge m hm)).symm⟩

/-! ### Section 4: Tetrahedral Conjugacy ($A_4$) -/

private noncomputable def flipY : SO3 :=
  mkSO3 !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.det_fin_three])

private lemma flipY_val : flipY.1 = !![-1, 0, 0; 0, 1, 0; 0, 0, -1] := rfl

private lemma flipY_sq : flipY ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, flipY_val]

private lemma flipX_mul_flipY : flipX * flipY = octFlipZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
      flipX_val, flipY_val, octFlipZ_val]

private noncomputable def v4Elem : Fin 4 → SO3
  | 0 => 1 | 1 => flipX | 2 => flipY | 3 => octFlipZ

private lemma v4Elem_entry (i : Fin 4) (a b : Fin 3) :
    (v4Elem i).1 a b = if a = b then
      ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] i a else 0 := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [v4Elem, flipX_val, flipY_val, octFlipZ_val]

private def v4Xor : Fin 4 → Fin 4 → Fin 4
  | 0, j => j | i, 0 => i | 1, 1 => 0 | 2, 2 => 0 | 3, 3 => 0
  | 1, 2 => 3 | 2, 1 => 3 | 1, 3 => 2 | 3, 1 => 2 | 2, 3 => 1 | 3, 2 => 1
  | _, _ => 0

private lemma octCycle_conj_v4Elem (i : Fin 4) :
    octCycle * v4Elem i * octCycle⁻¹ = v4Elem (![0, 2, 3, 1] i) := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [Submonoid.coe_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      v4Elem_entry, octCycle_val, so3_inv_val]

private lemma v4Elem_mem_tetrahedralSO3 (i : Fin 4) : v4Elem i ∈ tetrahedralSO3 := by
  have hfz := mem_tetrahedralSO3_gens.1; have hoc := mem_tetrahedralSO3_gens.2
  have hfx : flipX ∈ tetrahedralSO3 :=
    (show flipX = octCycle * octFlipZ * octCycle⁻¹ by
      simpa [v4Elem] using (octCycle_conj_v4Elem 3).symm) ▸
      tetrahedralSO3.mul_mem (tetrahedralSO3.mul_mem hoc hfz) (tetrahedralSO3.inv_mem hoc)
  have hfy : flipY ∈ tetrahedralSO3 :=
    (show flipY = octCycle * flipX * octCycle⁻¹ by
      simpa [v4Elem] using (octCycle_conj_v4Elem 1).symm) ▸
      tetrahedralSO3.mul_mem (tetrahedralSO3.mul_mem hoc hfx) (tetrahedralSO3.inv_mem hoc)
  fin_cases i <;> first | exact tetrahedralSO3.one_mem | exact hfx | exact hfy | exact hfz

private lemma v4Elem_sq (i : Fin 4) : v4Elem i ^ 2 = 1 := by
  fin_cases i <;> first
    | exact one_pow 2 | exact flipX_sq | exact flipY_sq | exact oct_gens_props.2.2.2.2.1

private lemma v4Elem_offdiag (i : Fin 4) {a b : Fin 3} (h : a ≠ b) : (v4Elem i).1 a b = 0 := by
  simp [v4Elem_entry, h]

private lemma v4Elem_sum_eq (i : Fin 4) (f : Fin 3 → ℝ) (k : Fin 3) :
    (∑ j : Fin 3, (v4Elem i).1 k j * f j) = (v4Elem i).1 k k * f k :=
  Finset.sum_eq_single k (fun _ _ hj => by rw [v4Elem_offdiag i hj.symm, zero_mul])
    (fun h => absurd (Finset.mem_univ k) h)

private lemma v4Elem_inj : Function.Injective v4Elem := fun i j h => by
  have h00 := congr_arg (fun A : SO3 => A.1 0 0) h
  have h11 := congr_arg (fun A : SO3 => A.1 1 1) h
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by
    simp [v4Elem_entry] at h00 h11; linarith)

private lemma v4Elem_mul (i j : Fin 4) : v4Elem i * v4Elem j = v4Elem (v4Xor i j) := by
  ext a b; rw [Submonoid.coe_mul, Matrix.mul_apply, v4Elem_sum_eq]
  by_cases hab : a = b
  · subst hab; fin_cases i <;> fin_cases j <;> fin_cases a <;> simp [v4Elem_entry, v4Xor]
  · rw [v4Elem_offdiag j hab, v4Elem_offdiag (v4Xor i j) hab, mul_zero]

private lemma octCycle_pow_conj_v4Elem (k : ℕ) (i : Fin 4) :
    ∃ j : Fin 4, octCycle ^ k * v4Elem i * (octCycle ^ k)⁻¹ = v4Elem j := by
  induction k generalizing i with
  | zero => exact ⟨i, by simp⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih i
    exact ⟨![0, 2, 3, 1] j, by rw [show octCycle ^ (k + 1) * v4Elem i * (octCycle ^ (k + 1))⁻¹ =
      octCycle * (octCycle ^ k * v4Elem i * (octCycle ^ k)⁻¹) * octCycle⁻¹ by rw [pow_succ']; group,
      hj, octCycle_conj_v4Elem j]⟩

private lemma tetrahedralSO3_normal_form (w : SO3) (hw : w ∈ tetrahedralSO3) :
    ∃ (i : Fin 4) (k : Fin 3), w = v4Elem i * octCycle ^ k.val := by
  have hoct_mod : ∀ n : ℕ, octCycle ^ n = octCycle ^ (n % 3) := fun n => by conv_lhs =>
    rw [← Nat.mod_add_div n 3, pow_add, pow_mul, oct_gens_props.2.2.1, one_pow, mul_one]
  let T : Subgroup SO3 :=
    { carrier := {A : SO3 | ∃ (i : Fin 4) (k : Fin 3), A = v4Elem i * octCycle ^ k.val}
      one_mem' := ⟨0, 0, by simp [v4Elem]⟩
      mul_mem' := by
        rintro _ _ ⟨i, k, rfl⟩ ⟨j, l, rfl⟩
        obtain ⟨j', hj'⟩ := octCycle_pow_conj_v4Elem k.val j
        refine ⟨v4Xor i j', ⟨(k.val + l.val) % 3, Nat.mod_lt _ (by omega)⟩, ?_⟩
        rw [show (v4Elem i * octCycle ^ k.val) * (v4Elem j * octCycle ^ l.val) = v4Elem i *
          (octCycle ^ k.val * v4Elem j * (octCycle ^ k.val)⁻¹) * octCycle ^ (k.val + l.val) by
            rw [pow_add]; group, hj', hoct_mod, v4Elem_mul]
      inv_mem' := by
        rintro _ ⟨i, k, rfl⟩; let r : Fin 3 := ⟨(3 - k.val) % 3, Nat.mod_lt _ (by omega)⟩
        have hk_inv : (octCycle ^ k.val)⁻¹ = octCycle ^ r.val := inv_eq_of_mul_eq_one_right
          (by rw [← pow_add, hoct_mod, show (k.val + r.val) % 3 = 0 by dsimp [r]; omega, pow_zero])
        obtain ⟨j, hj⟩ := octCycle_pow_conj_v4Elem r.val i
        exact ⟨j, r, by rw [mul_inv_rev, hk_inv, inv_eq_of_mul_eq_one_right (by
          simpa [sq] using v4Elem_sq i), ← hj]; group⟩ }
  have hle : tetrahedralSO3 ≤ T :=
    tetrahedralSO3_le_iff.mpr ⟨⟨3, 0, by simp [v4Elem]⟩, ⟨0, 1, by simp [v4Elem]⟩⟩
  exact hle hw

private lemma v4_mul_octCycle_col0_zero (i : Fin 4) (k a : Fin 3) :
    (v4Elem i * octCycle ^ k.val).1 a 0 = 0 ↔ a ≠ k := by
  fin_cases k <;> fin_cases i <;> fin_cases a <;>
    simp [Submonoid.coe_mul, Matrix.mul_apply, v4Elem_entry, octCycle_val, pow_succ]

private lemma finite_and_card_tetrahedralSO3 :
    Finite tetrahedralSO3 ∧ Nat.card tetrahedralSO3 = 12 := by
  classical
  have hinj : Function.Injective (fun p : Fin 4 × Fin 3 => v4Elem p.1 * octCycle ^ p.2.val) := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
    have hk : k₁ = k₂ := by_contra fun hne => (v4_mul_octCycle_col0_zero i₁ k₁ k₁).mp
      ((congr_arg (fun A : SO3 => A.1 k₁ 0) heq).trans
        ((v4_mul_octCycle_col0_zero i₂ k₂ k₁).mpr hne)) rfl
    subst hk; exact Prod.ext (v4Elem_inj (mul_right_cancel heq)) rfl
  let g : Fin 4 × Fin 3 → tetrahedralSO3 := fun p => ⟨v4Elem p.1 * octCycle ^ p.2.val,
    tetrahedralSO3.mul_mem (v4Elem_mem_tetrahedralSO3 p.1)
      (tetrahedralSO3.pow_mem mem_tetrahedralSO3_gens.2 p.2.val)⟩
  have hb : Function.Bijective g := ⟨fun _ _ h => hinj (congr_arg Subtype.val h), fun w => by
    obtain ⟨i, k, hw⟩ := tetrahedralSO3_normal_form w.1 w.2; exact ⟨(i, k), Subtype.ext hw.symm⟩⟩
  exact ⟨Finite.of_surjective g hb.2, by rw [Nat.card_congr (Equiv.ofBijective g hb).symm,
    Nat.card_prod, Nat.card_fin, Nat.card_fin]⟩

private lemma eq_of_isCyclic_sq_eq_one {K : Type*} [Group K] [Finite K] [IsCyclic K]
    {u w : K} (hu1 : u ≠ 1) (hw1 : w ≠ 1) (hu2 : u ^ 2 = 1) (hw2 : w ^ 2 = 1) : u = w := by
  let _ := Fintype.ofFinite K
  have hord : ∀ x : K, x ≠ 1 → x ^ 2 = 1 → orderOf x = 2 := fun x hx1 hx2 =>
    (orderOf_eq_iff (by omega)).mpr
      ⟨hx2, fun m _ _ => by rw [show m = 1 by omega, pow_one]; exact hx1⟩
  have h1 := IsCyclic.card_orderOf_eq_totient (α := K)
    ((hord u hu1 hu2) ▸ orderOf_dvd_card (x := u))
  norm_num at h1
  exact Finset.card_le_one.mp h1.le u (by simp [hord u hu1 hu2]) w (by simp [hord w hw1 hw2])

private lemma v4Elem_conj_entry (i : Fin 4) (M : SO3) (a b : Fin 3) :
    (v4Elem i * M * (v4Elem i)⁻¹).1 a b = (v4Elem i).1 a a * (v4Elem i).1 b b * M.1 a b := by
  rw [inv_eq_of_mul_eq_one_right (by simpa [sq] using v4Elem_sq i), Submonoid.coe_mul,
    Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single b
      (fun _ _ hj => by rw [v4Elem_offdiag i hj, mul_zero]) (fun h => absurd (Finset.mem_univ b) h),
    Matrix.mul_apply, v4Elem_sum_eq]; ring

private lemma tetrahedral_conjugacy (H : Subgroup SO3) [Finite H]
    (heq : Nonempty (H ≃* alternatingGroup (Fin 4))) :
    ∃ P : SO3, H.map (MulAut.conj P).toMonoidHom = tetrahedralSO3 := by
  obtain ⟨φ⟩ := heq
  let α : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by simp [Equiv.Perm.mem_alternatingGroup]⟩
  let β : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by simp [Equiv.Perm.mem_alternatingGroup]⟩
  let ρ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by simp [Equiv.Perm.mem_alternatingGroup]⟩
  let a₀ := φ.symm α; let b₀ := φ.symm β; let r₀ := φ.symm ρ
  have hne1_of : ∀ {σ : alternatingGroup (Fin 4)}, σ ≠ 1 → (φ.symm σ : SO3) ≠ 1 :=
    fun hσ h => hσ (by simpa using congr_arg φ (Subtype.ext h : φ.symm _ = 1))
  have ha_ne1 := hne1_of (σ := α) (by decide)
  have hb_ne1 := hne1_of (σ := β) (by decide)
  have hab_ne : a₀ ≠ b₀ := fun h => absurd (φ.symm.injective h) (by decide)
  have hp : ∀ {u v : alternatingGroup (Fin 4)}, u.1 = v.1 → φ.symm u = φ.symm v :=
    fun h => congr_arg φ.symm (Subtype.ext h)
  have hsq1 : ∀ {σ : alternatingGroup (Fin 4)}, σ ^ 2 = 1 → φ.symm σ ^ 2 = 1 :=
    fun h => by rw [← map_pow, h, map_one]
  have ha_sq : a₀ ^ 2 = 1 := hsq1 (σ := α) (by decide)
  have hb_sq : b₀ ^ 2 = 1 := hsq1 (σ := β) (by decide)
  have hab_comm : a₀ * b₀ = b₀ * a₀ := by
    simpa [a₀, b₀] using hp (u := α * β) (v := β * α) (by decide)
  have hr_conj_a : r₀ * a₀ * r₀⁻¹ = b₀ := by
    simpa [a₀, b₀, r₀] using hp (u := ρ * α * ρ⁻¹) (v := β) (by decide)
  have hr_conj_b : r₀ * b₀ * r₀⁻¹ = a₀ * b₀ := by
    simpa [a₀, b₀, r₀] using hp (u := ρ * β * ρ⁻¹) (v := α * β) (by decide)
  obtain ⟨e₀, he₀_mem, he₀_norm⟩ := unitVecOfAxis (rotationAxis ha_ne1)
  obtain ⟨e₁, he₁_mem, he₁_norm⟩ := unitVecOfAxis (rotationAxis hb_ne1)
  have ha_e₀ : (a₀ : SO3).1 *ᵥ e₀ = e₀ := (mem_rotationAxis_iff ha_ne1 e₀).mp he₀_mem
  have hb_e₁ : (b₀ : SO3).1 *ᵥ e₁ = e₁ := (mem_rotationAxis_iff hb_ne1 e₁).mp he₁_mem
  have hnot_fix : ∀ {x y : H} (hx : (x : SO3) ≠ 1) (hy : (y : SO3) ≠ 1),
      x ≠ y → x ^ 2 = 1 → y ^ 2 = 1 → y ∉ axisFixSubgroup H (rotationAxis hx) :=
    fun {x y} hx hy hxy hx2 hy2 hfix => by
      have _ := isCyclic_axisFixSubgroup H (rotationAxis hx)
      exact hxy (congr_arg Subtype.val (eq_of_isCyclic_sq_eq_one
        (K := axisFixSubgroup H (rotationAxis hx))
        (u := ⟨x, mem_axisFixSubgroup_iff.mpr fun v hv => (mem_rotationAxis_iff hx v).mp hv⟩)
        (w := ⟨y, hfix⟩) (fun h => hx (congr_arg Subtype.val (congr_arg Subtype.val h)))
        (fun h => hy (congr_arg Subtype.val (congr_arg Subtype.val h)))
        (Subtype.ext hx2) (Subtype.ext hy2)))
  have hstab : ∀ {x y : H} (hx : (x : SO3) ≠ 1), x * y = y * x →
      y ∈ axisStabilizer H (rotationAxis hx) := fun {x y} hx hxy =>
    mem_axisStabilizer_iff.mpr (eq_rotationAxis_of_fixed hx (x := (y : SO3) • rotationAxis hx)
      fun v ⟨w, hw, hvw⟩ => by rw [← hvw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        ← Submonoid.coe_mul, ← Subgroup.coe_mul, hxy, Subgroup.coe_mul, Submonoid.coe_mul,
        ← Matrix.mulVec_mulVec, (mem_rotationAxis_iff hx w).mp hw])
  have hb_e₀ : (b₀ : SO3).1 *ᵥ e₀ = -e₀ := neg_mulVec_of_not_mem_axisFix
    (hstab ha_ne1 hab_comm) (hnot_fix ha_ne1 hb_ne1 hab_ne ha_sq hb_sq) he₀_mem
    (fun h => by simp [h] at he₀_norm)
  have ha_e₁ : (a₀ : SO3).1 *ᵥ e₁ = -e₁ := neg_mulVec_of_not_mem_axisFix
    (hstab hb_ne1 hab_comm.symm) (hnot_fix hb_ne1 ha_ne1 hab_ne.symm hb_sq ha_sq) he₁_mem
    (fun h => by simp [h] at he₁_norm)
  have he₀₁ : e₀ ⬝ᵥ e₁ = 0 := by
    have := (so3_mulVec_dotProduct b₀ e₀ e₁).symm
    rw [hb_e₀, hb_e₁, neg_dotProduct] at this; linarith
  let Q := so3OfUnitPair e₀ e₁ he₀_norm he₁_norm he₀₁
  have hQ_e0 := so3OfUnitPair_mulVec_e0 e₀ e₁ he₀_norm he₁_norm he₀₁
  have hQ_e1 := so3OfUnitPair_mulVec_e1 e₀ e₁ he₀_norm he₁_norm he₀₁
  let P₁ := Q⁻¹; let a' := P₁ * (a₀ : SO3) * P₁⁻¹
  let b' := P₁ * (b₀ : SO3) * P₁⁻¹; let r' := P₁ * (r₀ : SO3) * P₁⁻¹
  have hdiag : ∀ (x : H) {c₀ c₁ : ℝ}, c₀ ^ 2 = 1 → c₁ ^ 2 = 1 →
      (x : SO3).1 *ᵥ e₀ = c₀ • e₀ → (x : SO3).1 *ᵥ e₁ = c₁ • e₁ →
      (P₁ * (x : SO3) * P₁⁻¹).1 = !![c₀, 0, 0; 0, c₁, 0; 0, 0, c₀ * c₁] :=
    fun x {c₀ c₁} hc₀ hc₁ hx₀ hx₁ => so3_eq_diag_of_mulVec01 hc₀ hc₁
      (by simpa only [P₁, inv_inv, Submonoid.coe_mul] using
        so3_inv_conj_mulVec_smul Q x (c := c₀) hQ_e0 hx₀)
      (by simpa only [P₁, inv_inv, Submonoid.coe_mul] using
        so3_inv_conj_mulVec_smul Q x (c := c₁) hQ_e1 hx₁)
  have ha'_eq : a' = flipX := Subtype.ext (by
    rw [hdiag a₀ (c₀ := 1) (c₁ := -1) (by norm_num) (by norm_num)
      (by simpa only [one_smul] using ha_e₀) (by simpa only [neg_smul, one_smul] using ha_e₁)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [flipX_val])
  have hb'_eq : b' = flipY := Subtype.ext (by
    rw [hdiag b₀ (c₀ := -1) (c₁ := 1) (by norm_num) (by norm_num)
      (by simpa only [neg_smul, one_smul] using hb_e₀) (by simpa only [one_smul] using hb_e₁)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [flipY_val])
  have hc'_eq : a' * b' = octFlipZ := by rw [ha'_eq, hb'_eq, flipX_mul_flipY]
  have hr'_ab : r' * a' * r'⁻¹ = b' := by
    simpa [a', b', r', mul_assoc] using congr_arg (fun x : H => P₁ * (x : SO3) * P₁⁻¹) hr_conj_a
  have hr'_bc : r' * b' * r'⁻¹ = a' * b' := by
    simpa [a', b', r', mul_assoc] using congr_arg (fun x : H => P₁ * (x : SO3) * P₁⁻¹) hr_conj_b
  have hr'_ca : r' * (a' * b') * r'⁻¹ = a' := by
    rw [show r' * (a' * b') * r'⁻¹ = (r' * a' * r'⁻¹) * (r' * b' * r'⁻¹) by group,
      hr'_ab, hr'_bc, hc'_eq, hb'_eq, ha'_eq]; exact v4Elem_mul 2 3
  have hcm : ∀ {A B : SO3}, r' * A * r'⁻¹ = B →
      ∀ i j : Fin 3, (B.1 * r'.1) i j = (r'.1 * A.1) i j := fun {A B} h i j =>
    congr_fun (congr_fun (congr_arg Subtype.val (by rw [← h]; group : B * r' = r' * A)) i) j
  have ⟨hr00, hr20, hr01, hr11, hr12, hr22⟩ : r'.1 0 0 = 0 ∧ r'.1 2 0 = 0 ∧
      r'.1 0 1 = 0 ∧ r'.1 1 1 = 0 ∧ r'.1 1 2 = 0 ∧ r'.1 2 2 = 0 := by
    have h1 := hcm hr'_ab 0 0; have h2 := hcm hr'_ab 2 0; rw [ha'_eq, hb'_eq] at h1 h2
    have h3 := hcm hr'_bc 0 1; have h4 := hcm hr'_bc 1 1; rw [hc'_eq, hb'_eq] at h3 h4
    have h5 := hcm hr'_ca 1 2; have h6 := hcm hr'_ca 2 2; rw [hc'_eq, ha'_eq] at h5 h6
    simp [flipX_val, flipY_val, octFlipZ_val, Matrix.mul_apply,
      Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hcol_sq : ∀ j : Fin 3, r'.1 0 j ^ 2 + r'.1 1 j ^ 2 + r'.1 2 j ^ 2 = 1 := fun j => by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using
      congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j j) (so3_mul_transpose r')
  have hr10_sq := sq_eq_one_iff.mp (by simpa [hr00, hr20] using hcol_sq 0 : r'.1 1 0 ^ 2 = 1)
  have hr21_sq := sq_eq_one_iff.mp (by simpa [hr01, hr11] using hcol_sq 1 : r'.1 2 1 ^ 2 = 1)
  have hr02_sq := sq_eq_one_iff.mp (by simpa [hr12, hr22] using hcol_sq 2 : r'.1 0 2 ^ 2 = 1)
  have hdet_r' : r'.1 0 2 * r'.1 1 0 * r'.1 2 1 = 1 := by
    have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp r'.2).2
    simp only [Matrix.det_fin_three, hr00, hr20, hr01, hr11, hr12, hr22] at hdet; linarith
  have hD_of : ∀ i : Fin 4,
      (v4Elem i).1 0 0 * (v4Elem i).1 2 2 * r'.1 0 2 = 1 ∧
      (v4Elem i).1 1 1 * (v4Elem i).1 0 0 * r'.1 1 0 = 1 ∧
      (v4Elem i).1 2 2 * (v4Elem i).1 1 1 * r'.1 2 1 = 1 →
      ∃ D : SO3, D * octFlipZ * D⁻¹ = octFlipZ ∧ D * r' * D⁻¹ = octCycle :=
    fun i ⟨h02', h10', h21'⟩ => ⟨v4Elem i, by
      rw [inv_eq_of_mul_eq_one_right (by simpa [sq] using v4Elem_sq i)]
      change v4Elem i * v4Elem 3 * v4Elem i = v4Elem 3
      rw [v4Elem_mul, v4Elem_mul]; congr 1; fin_cases i <;> rfl,
     by ext a b; rw [v4Elem_conj_entry]; fin_cases a <;> fin_cases b <;>
        simp [octCycle_val, hr00, hr20, hr01, hr11, hr12, hr22, h02', h10', h21']⟩
  have hex_D : ∃ D : SO3, D * octFlipZ * D⁻¹ = octFlipZ ∧ D * r' * D⁻¹ = octCycle := by
    rcases hr02_sq with h02 | h02 <;> rcases hr10_sq with h10 | h10 <;>
      rcases hr21_sq with h21 | h21 <;> rw [h02, h10, h21] at hdet_r'
    all_goals try (norm_num at hdet_r'; done)
    · exact hD_of 0 (by simp [v4Elem_entry, h02, h10, h21])
    · exact hD_of 2 (by simp [v4Elem_entry, h02, h10, h21])
    · exact hD_of 3 (by simp [v4Elem_entry, h02, h10, h21])
    · exact hD_of 1 (by simp [v4Elem_entry, h02, h10, h21])
  obtain ⟨D, hD_fz, hD_cyc⟩ := hex_D
  let P := D * P₁; let H' := H.map (MulAut.conj P).toMonoidHom; have := finite_map_conj H P
  have hle : tetrahedralSO3 ≤ H' := tetrahedralSO3_le_iff.mpr
    ⟨⟨((a₀ * b₀ : H) : SO3), (a₀ * b₀).2, by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_mul]
        rw [show P * ((a₀ : SO3) * (b₀ : SO3)) * P⁻¹ = D * (a' * b') * D⁻¹ by
          simp [P, a', b', mul_assoc], hc'_eq, hD_fz]⟩,
      ⟨(r₀ : SO3), r₀.2, by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        rw [show P * (r₀ : SO3) * P⁻¹ = D * r' * D⁻¹ by simp [P, r', mul_assoc], hD_cyc]⟩⟩
  have hcard_le : Nat.card H' ≤ Nat.card tetrahedralSO3 := by
    rw [nat_card_map_conj, Nat.card_congr φ.toEquiv, nat_card_alternatingGroup, Nat.card_fin,
      finite_and_card_tetrahedralSO3.2]
    norm_num [Nat.factorial]
  exact ⟨P, (Subgroup.eq_of_le_of_card_ge hle hcard_le).symm⟩

/-! ### Section 5: Octahedral Conjugacy ($S_4$) -/

private noncomputable def colCode (v : Fin 3 → ℝ) : Fin 3 × Bool := by
  classical
  exact if v 0 ≠ 0 then (0, decide (v 0 = 1))
    else if v 1 ≠ 0 then (1, decide (v 1 = 1)) else (2, decide (v 2 = 1))

private lemma signed_unit_vec_cases (u : Fin 3 → ℝ)
    (hu : ∀ i, u i ∈ ({-1, 0, 1} : Set ℝ)) (hnorm : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    ∃ (k : Fin 3) (s : Bool), u = (if s then (1 : ℝ) else -1) • Pi.single k 1 := by
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1 h2
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  all_goals try (exfalso; norm_num [h0, h1, h2] at hnorm; done)
  · exact ⟨0, false, funext fun i => by fin_cases i <;> simp [h0, h1, h2]⟩
  · exact ⟨1, false, funext fun i => by fin_cases i <;> simp [h0, h1, h2]⟩
  · exact ⟨2, false, funext fun i => by fin_cases i <;> simp [h0, h1, h2]⟩
  · exact ⟨2, true, funext fun i => by fin_cases i <;> simp [h0, h1, h2]⟩
  · exact ⟨1, true, funext fun i => by fin_cases i <;> simp [h0, h1, h2]⟩
  · exact ⟨0, true, funext fun i => by fin_cases i <;> simp [h0, h1, h2]⟩

private lemma colCode_spec (u : Fin 3 → ℝ)
    (hu : ∀ i, u i ∈ ({-1, 0, 1} : Set ℝ)) (hnorm : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    u = (if (colCode u).2 then (1 : ℝ) else -1) • Pi.single (colCode u).1 1 := by
  classical
  obtain ⟨k, s, rfl⟩ := signed_unit_vec_cases u hu hnorm
  fin_cases k <;> cases s <;> ext i <;> fin_cases i <;> simp [colCode]

private noncomputable def octSignedPermSubgroup : Subgroup SO3 where
  carrier := {A : SO3 | ∀ i j : Fin 3, A.1 i j ∈ ({-1, 0, 1} : Set ℝ)}
  one_mem' i j := by fin_cases i <;> fin_cases j <;> simp
  mul_mem' {A B} hA hB i j := by
    have hrow : A.1 i 0 ^ 2 + A.1 i 1 ^ 2 + A.1 i 2 ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using
        congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i)
          (mul_eq_one_comm.mp (so3_mul_transpose A))
    obtain ⟨k, s, hk⟩ := signed_unit_vec_cases (fun r => A.1 i r) (hA i) hrow
    have hneg : ∀ {x : ℝ}, x ∈ ({-1, 0, 1} : Set ℝ) → -x ∈ ({-1, 0, 1} : Set ℝ) := by
      rintro x (rfl | rfl | rfl) <;> norm_num
    rw [show (A * B).1 i j = (fun r => A.1 i r) ⬝ᵥ (fun r => B.1 r j) by
      simp [Matrix.mul_apply, dotProduct], hk, smul_dotProduct, single_dotProduct, smul_eq_mul,
      one_mul]
    cases s <;> [simpa using hneg (hB k j); simpa using hB k j]
  inv_mem' {A} hA i j := by rw [so3_inv_val, Matrix.transpose_apply]; exact hA j i

private lemma finite_and_card_le_octSignedPermSubgroup :
    Finite octSignedPermSubgroup ∧ Nat.card octSignedPermSubgroup ≤ 24 := by
  classical
  let Target := {p : (Fin 3 × Bool) × (Fin 3 × Bool) // p.1.1 ≠ p.2.1}
  have hcol_norm : ∀ (A : SO3) (j : Fin 3), A.1 0 j ^ 2 + A.1 1 j ^ 2 + A.1 2 j ^ 2 = 1 :=
    fun A j => by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using
        congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j j) (so3_mul_transpose A)
  have hcol01_dot : ∀ A : SO3,
      A.1 0 0 * A.1 0 1 + A.1 1 0 * A.1 1 1 + A.1 2 0 * A.1 2 1 = 0 := fun A => by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using
      congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) (so3_mul_transpose A)
  have hne_code : ∀ {v w : Fin 3 → ℝ}, (∀ i, v i ∈ ({-1, 0, 1} : Set ℝ)) →
      (∀ i, w i ∈ ({-1, 0, 1} : Set ℝ)) → v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 →
      w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 → v 0 * w 0 + v 1 * w 1 + v 2 * w 2 = 0 →
      (colCode v).1 ≠ (colCode w).1 := fun {v w} hv hw hvn hwn hdot heq => by
    have hdot' : v ⬝ᵥ w = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hdot
    rw [colCode_spec v hv hvn, colCode_spec w hw hwn, heq] at hdot'
    simp only [dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one] at hdot'
    revert hdot'; cases (colCode v).2 <;> cases (colCode w).2 <;> norm_num
  let emb : octSignedPermSubgroup → Target := fun A =>
    ⟨(colCode (fun i => A.1.1 i 0), colCode (fun i => A.1.1 i 1)), hne_code (fun i => A.2 i 0)
      (fun i => A.2 i 1) (hcol_norm A.1 0) (hcol_norm A.1 1) (hcol01_dot A.1)⟩
  have hemb_inj : Function.Injective emb := fun A B hab => Subtype.ext (by
    have hp := congr_arg Subtype.val hab
    have hc : ∀ k : Fin 3, colCode (fun i => A.1.1 i k) = colCode (fun i => B.1.1 i k) →
        (B.1⁻¹ * A.1).1 *ᵥ Pi.single k 1 = (1 : ℝ) • Pi.single k 1 := fun k hck => by
      have h1 := colCode_spec (fun r => A.1.1 r k) (fun r => A.2 r k) (hcol_norm A.1 k)
      rw [hck, ← colCode_spec (fun r => B.1.1 r k) (fun r => B.2 r k) (hcol_norm B.1 k)] at h1
      have hv : A.1.1 *ᵥ Pi.single k 1 = B.1.1 *ᵥ Pi.single k 1 := by
        ext i; simp [Matrix.mulVec_single, congr_fun h1 i]
      rw [one_smul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_mulVec,
        ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, Matrix.one_mulVec]
    have hM1 : B.1⁻¹ * A.1 = 1 := Subtype.ext (by
      rw [so3_eq_diag_of_mulVec01 (by norm_num) (by norm_num)
        (hc 0 (congr_arg Prod.fst hp)) (hc 1 (congr_arg Prod.snd hp))]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff])
    exact (inv_mul_eq_one.mp hM1).symm)
  have hfin := Finite.of_injective emb hemb_inj; let _ := Fintype.ofFinite octSignedPermSubgroup
  exact ⟨hfin, by
    rw [Nat.card_eq_fintype_card, ← show Fintype.card Target = 24 by decide]
    exact Fintype.card_le_of_injective emb hemb_inj⟩

private lemma octahedralSO3_eq_octSignedPermSubgroup :
    octahedralSO3 = octSignedPermSubgroup := by
  have htet_le : tetrahedralSO3 ≤ octahedralSO3 := by
    rw [tetrahedralSO3_le_iff]
    exact ⟨Subgroup.pow_mem _ mem_octahedralSO3_gens.1 2, mem_octahedralSO3_gens.2⟩
  have hoct_le : octahedralSO3 ≤ octSignedPermSubgroup := by
    rw [octahedralSO3_le_iff]
    exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [octRotZ_val],
      fun i j => by fin_cases i <;> fin_cases j <;> simp [octCycle_val]⟩
  have := finite_and_card_le_octSignedPermSubgroup.1; have := finite_and_card_tetrahedralSO3.1
  have := Finite.of_injective (Subgroup.inclusion hoct_le) (Subgroup.inclusion_injective _)
  have hrot_not : octRotZ ∉ tetrahedralSO3 := fun hmem => by
    obtain ⟨i, k, hk⟩ := tetrahedralSO3_normal_form octRotZ hmem
    have h01 := congr_arg (fun A : SO3 => A.1 0 1) hk
    have h22 := congr_arg (fun A : SO3 => A.1 2 2) hk
    fin_cases i <;> fin_cases k <;> simp [Submonoid.coe_mul, Matrix.mul_apply,
      v4Elem_entry, octCycle_val, octRotZ_val, pow_succ] at h01 h22
  have hne12 : Nat.card octahedralSO3 ≠ 12 := fun h12 => hrot_not
    ((Subgroup.eq_of_le_of_card_ge htet_le (by rw [finite_and_card_tetrahedralSO3.2, h12])).symm ▸
      mem_octahedralSO3_gens.1)
  have hdvd12 : 12 ∣ Nat.card octahedralSO3 := finite_and_card_tetrahedralSO3.2 ▸
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe htet_le).toEquiv) ▸
      Subgroup.card_subgroup_dvd_card _
  have hcard_le24 : Nat.card octahedralSO3 ≤ 24 :=
    (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hoct_le)).trans
      finite_and_card_le_octSignedPermSubgroup.2
  obtain ⟨q, hq⟩ := hdvd12; have hq_pos : 0 < Nat.card octahedralSO3 := Nat.card_pos
  rw [hq] at hcard_le24 hq_pos
  have hq2 : q = 2 := (by omega : q = 1 ∨ q = 2).resolve_left
    fun hq1 => hne12 (by rw [hq, hq1, mul_one])
  exact Subgroup.eq_of_le_of_card_ge hoct_le
    (by rw [hq, hq2]; exact finite_and_card_le_octSignedPermSubgroup.2)

private lemma v4_mul_octCycle_sq_ne_one {i : Fin 4} {k : Fin 3} (hk : k ≠ 0) :
    (v4Elem i * octCycle ^ k.val) ^ 2 ≠ 1 := fun h2 => by
  have h00 := congr_arg (fun A : SO3 => A.1 0 0) h2
  fin_cases k
  · exact hk rfl
  all_goals fin_cases i <;> simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
    v4Elem_entry, octCycle_val, pow_succ] at h00

private lemma tetrahedralSO3_sq_eq_one_mem_v4 {w : SO3} (hw : w ∈ tetrahedralSO3)
    (hw2 : w ^ 2 = 1) : ∃ i : Fin 4, w = v4Elem i := by
  obtain ⟨i, k, rfl⟩ := tetrahedralSO3_normal_form w hw
  exact if hk : k = 0 then ⟨i, by simp [hk]⟩ else absurd hw2 (v4_mul_octCycle_sq_ne_one hk)

private lemma v4Elem_fix_vec_mem_signed {i : Fin 4} (hi : i ≠ 0) {y : Fin 3 → ℝ}
    (hfix : (v4Elem i).1 *ᵥ y = y) (hnorm : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1) :
    ∀ r : Fin 3, y r ∈ ({-1, 0, 1} : Set ℝ) := by
  have hd : ∀ k : Fin 3, (v4Elem i).1 k k = -1 → y k = 0 := fun k hk => by
    have h1 : (v4Elem i).1 k k * y k = y k := by
      simpa [Matrix.mulVec, dotProduct, v4Elem_sum_eq] using congr_fun hfix k
    rw [hk] at h1; linarith
  have hs : ∀ {a b c : ℝ}, b = 0 → c = 0 → a ^ 2 + b ^ 2 + c ^ 2 = 1 →
      a ∈ ({-1, 0, 1} : Set ℝ) := fun {a b c} hb hc h1 => by
    rcases sq_eq_one_iff.mp (by rw [hb, hc] at h1; linarith : a ^ 2 = 1) with h | h <;> simp [h]
  intro r; fin_cases i
  · exact absurd rfl hi
  · have h1 := hd 1 (by simp [v4Elem_entry]); have h2 := hd 2 (by simp [v4Elem_entry])
    fin_cases r <;> first | exact hs h1 h2 hnorm | simp [h1, h2]
  · have h0 := hd 0 (by simp [v4Elem_entry]); have h2 := hd 2 (by simp [v4Elem_entry])
    fin_cases r <;> first | exact hs (a := y 1) h0 h2 (by linarith) | simp [h0, h2]
  · have h0 := hd 0 (by simp [v4Elem_entry]); have h1 := hd 1 (by simp [v4Elem_entry])
    fin_cases r <;> first | exact hs (a := y 2) h0 h1 (by linarith) | simp [h0, h1]

private lemma octahedral_conjugacy (G : Subgroup SO3) [Finite G]
    (heq : Nonempty (G ≃* Equiv.Perm (Fin 4))) :
    ∃ P : SO3, G.map (MulAut.conj P).toMonoidHom = octahedralSO3 := by
  obtain ⟨φ⟩ := heq
  let H₀ := (alternatingGroup (Fin 4)).comap φ.toMonoidHom; let H := H₀.map G.subtype
  have hfinH := Finite.of_equiv H₀
    (Subgroup.equivMapOfInjective H₀ G.subtype G.subtype_injective).toEquiv
  let eH₀ : H₀ ≃* alternatingGroup (Fin 4) :=
    { toFun := fun g => ⟨φ g.1, g.2⟩, invFun := fun σ => ⟨φ.symm σ.1, by simp [H₀, σ.2]⟩,
      left_inv := fun g => Subtype.ext (φ.symm_apply_apply g.1),
      right_inv := fun σ => Subtype.ext (φ.apply_symm_apply σ.1),
      map_mul' := fun a b => Subtype.ext (φ.map_mul a.1 b.1) }
  obtain ⟨P, hP⟩ := tetrahedral_conjugacy H
    ⟨(Subgroup.equivMapOfInjective H₀ G.subtype G.subtype_injective).symm.trans eH₀⟩
  let G' := G.map (MulAut.conj P).toMonoidHom; have hfinG' := finite_map_conj G P
  have hnorm : ∀ u ∈ G', ∀ w ∈ tetrahedralSO3, u * w * u⁻¹ ∈ tetrahedralSO3 := by
    rintro _ ⟨g, hg, rfl⟩ w hw; rw [← hP] at hw ⊢; rcases hw with ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨(⟨g, hg⟩ * a * ⟨g, hg⟩⁻¹ : G).1, ⟨⟨g, hg⟩ * a * ⟨g, hg⟩⁻¹, by
      change φ _ ∈ alternatingGroup (Fin 4); simp only [map_mul, map_inv]
      exact alternatingGroup.normal.conj_mem _ ha _, rfl⟩, by simp [mul_assoc]⟩
  have hG'_le : G' ≤ octSignedPermSubgroup := fun u hu a j => by
    let v : SO3 := v4Elem ⟨j.val + 1, by omega⟩
    have hv_fix : v.1 *ᵥ Pi.single j 1 = Pi.single j 1 := by
      fin_cases j <;> ext r <;> fin_cases r <;> simp [v, Matrix.mulVec, dotProduct, v4Elem_entry]
    let w := u * v * u⁻¹
    have hw_sq : w ^ 2 = 1 := by
      rw [show w ^ 2 = u * v ^ 2 * u⁻¹ by dsimp [w]; rw [sq, sq]; group, v4Elem_sq]; group
    have hw_ne1 : w ≠ 1 := fun h1 => by
      have hv1 : v = v4Elem 0 := by rw [show v = u⁻¹ * w * u by dsimp [w]; group, h1]; simp [v4Elem]
      have hidx := v4Elem_inj hv1; fin_cases j <;> simp at hidx
    obtain ⟨i, hi⟩ := tetrahedralSO3_sq_eq_one_mem_v4
      (hnorm u hu v (v4Elem_mem_tetrahedralSO3 _)) hw_sq
    let y := u.1 *ᵥ Pi.single j 1
    have hy_norm : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
      simpa [y, dotProduct, Fin.sum_univ_three, sq] using
        (so3_mulVec_dotProduct u (Pi.single j 1) (Pi.single j 1)).trans
          (by fin_cases j <;> simp [dotProduct, Fin.sum_univ_three])
    rw [← show y a = u.1 a j by simp [y, Matrix.mulVec_single]]
    exact v4Elem_fix_vec_mem_signed (fun h0 => hw_ne1 (by dsimp [w]; rw [hi, h0]; rfl))
      (hi ▸ so3_conj_mulVec_fix hv_fix) hy_norm a
  have hcardG' : Nat.card G' = 24 := by
    rw [nat_card_map_conj, Nat.card_congr φ.toEquiv, Nat.card_perm, Nat.card_fin]; decide
  have := finite_and_card_le_octSignedPermSubgroup.1
  exact ⟨P, (Subgroup.eq_of_le_of_card_ge hG'_le
    (hcardG'.symm ▸ finite_and_card_le_octSignedPermSubgroup.2)).trans
      octahedralSO3_eq_octSignedPermSubgroup.symm⟩

/-! ### Section 6: Icosahedral Conjugacy ($A_5$) -/

private def fin4EquivNe4 : Fin 4 ≃ {x : Fin 5 // x ≠ 4} where
  toFun i := ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩
  invFun x := ⟨x.1.val, by have := x.2; omega⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

private noncomputable def alternatingFin5Stab4Subgroup : Subgroup (alternatingGroup (Fin 5)) where
  carrier := {σ | (σ : Equiv.Perm (Fin 5)) 4 = 4}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change ((a : Equiv.Perm (Fin 5)) ((b : Equiv.Perm (Fin 5)) 4)) = 4; rw [hb, ha]
  inv_mem' {a} ha := by
    change ((a : Equiv.Perm (Fin 5))⁻¹) 4 = 4; exact Equiv.Perm.inv_eq_iff_eq.mpr ha.symm

private noncomputable def alternatingFin5Stab4Equiv :
    alternatingFin5Stab4Subgroup ≃* alternatingGroup (Fin 4) := by
  let f := Equiv.Perm.extendDomainHom fin4EquivNe4
  let g : alternatingGroup (Fin 4) →* alternatingFin5Stab4Subgroup :=
    { toFun := fun σ => ⟨⟨f σ.1, Equiv.Perm.mem_alternatingGroup.mpr
          ((Equiv.Perm.sign_extendDomain σ.1 fin4EquivNe4).trans
            (Equiv.Perm.mem_alternatingGroup.mp σ.2))⟩,
        Equiv.Perm.extendDomain_apply_not_subtype σ.1 fin4EquivNe4 (by simp)⟩
      map_one' := Subtype.ext (Subtype.ext f.map_one)
      map_mul' := fun a b => Subtype.ext (Subtype.ext (f.map_mul a.1 b.1)) }
  refine (MulEquiv.ofBijective g ⟨fun _ _ h => Subtype.ext
    (Equiv.Perm.extendDomainHom_injective fin4EquivNe4
      (congr_arg Subtype.val (congr_arg Subtype.val h))), fun ⟨σ, hσ4⟩ => ?_⟩).symm
  have hσ4' : σ.1 4 = 4 := hσ4
  let q : Equiv.Perm {y : Fin 5 // y ≠ 4} := Equiv.Perm.subtypePerm σ.1 fun y =>
    not_congr ⟨fun h => σ.1.injective (h.trans hσ4'.symm), fun h => h ▸ hσ4'⟩
  let r := (fin4EquivNe4.trans q).trans fin4EquivNe4.symm
  have hr_ext : f r = σ.1 := Equiv.Perm.ext fun y => by
    by_cases hy4 : y = 4
    · exact hy4 ▸
        (Equiv.Perm.extendDomain_apply_not_subtype r fin4EquivNe4 (by simp)).trans hσ4'.symm
    · have h1 := Equiv.Perm.extendDomain_apply_image r fin4EquivNe4 (fin4EquivNe4.symm ⟨y, hy4⟩)
      change (f r) y = (fin4EquivNe4 (r (fin4EquivNe4.symm ⟨y, hy4⟩))).1 at h1
      simp [h1, r, q, Equiv.Perm.subtypePerm_apply]
  exact ⟨⟨r, Equiv.Perm.mem_alternatingGroup.mpr (by
    rw [← Equiv.Perm.sign_extendDomain r fin4EquivNe4]; change (f r).sign = 1
    rw [hr_ext]; exact Equiv.Perm.mem_alternatingGroup.mp σ.2)⟩, Subtype.ext (Subtype.ext hr_ext)⟩

private lemma alternating_fin5_order (σ : alternatingGroup (Fin 5)) :
    σ ^ 2 = 1 ∨ σ ^ 3 = 1 ∨ σ ^ 5 = 1 := by
  set p := σ.1; set m := p.cycleType
  have hm_sum : m.sum ≤ 5 := by
    rw [Equiv.Perm.sum_cycleType]; simpa [Fintype.card_fin] using Finset.card_le_univ p.support
  have hm_ge2 : ∀ x ∈ m, 2 ≤ x := fun _ hx => Equiv.Perm.two_le_of_mem_cycleType hx
  have hm_card_le : m.card ≤ 2 := by
    have h2m : ∀ s : Multiset ℕ, (∀ x ∈ s, 2 ≤ x) → 2 * s.card ≤ s.sum := fun s =>
      Multiset.induction_on s (fun _ => by simp) fun a s ih hs => by
        have := hs a (Multiset.mem_cons_self a s)
        have := ih fun _ hx => hs _ (Multiset.mem_cons_of_mem hx)
        simp only [Multiset.card_cons, Multiset.sum_cons]; omega
    have := h2m m hm_ge2; omega
  have hm_even : Even (m.sum + m.card) := by
    have hsign := Equiv.Perm.mem_alternatingGroup.mp σ.2
    rw [Equiv.Perm.sign_of_cycleType] at hsign
    exact (neg_one_pow_eq_one_iff_even (by decide)).mp hsign
  have hpow : ∀ n : ℕ, orderOf p = n → σ ^ n = 1 :=
    fun n hn => Subtype.ext (hn ▸ pow_orderOf_eq_one p)
  rcases (by omega : m.card = 0 ∨ m.card = 1 ∨ m.card = 2) with hc0 | hc1 | hc2
  · have h1 : σ = 1 :=
      Subtype.ext (Equiv.Perm.cycleType_eq_zero.mp (Multiset.card_eq_zero.mp hc0))
    left; rw [h1, one_pow]
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
    have := hm_ge2 a (ha ▸ Multiset.mem_singleton_self a)
    have : a ≤ 5 := by simpa [ha] using hm_sum
    obtain ⟨k, hk⟩ : Even (a + 1) := by simpa [ha] using hm_even
    have hord : orderOf p = a := by
      rw [← Equiv.Perm.lcm_cycleType, show p.cycleType = m from rfl, ha]; simp
    rcases (by omega : a = 3 ∨ a = 5) with rfl | rfl
    exacts [Or.inr (Or.inl (hpow 3 hord)), Or.inr (Or.inr (hpow 5 hord))]
  · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc2
    have := hm_ge2 a (hab ▸ by simp); have := hm_ge2 b (hab ▸ by simp)
    have : a + b ≤ 5 := by simpa [hab] using hm_sum
    obtain ⟨k, hk⟩ : Even (a + b + 2) := by simpa [hab] using hm_even
    left; exact hpow 2 (by rw [← Equiv.Perm.lcm_cycleType, show p.cycleType = m from rfl, hab,
      show a = 2 by omega, show b = 2 by omega]; decide)

private lemma alternating_fin5_exists_inv_of_order3 (c : alternatingGroup (Fin 5))
    (hc4 : (c : Equiv.Perm (Fin 5)) 4 = 4) (hc3 : c ^ 3 = 1) (hc1 : c ≠ 1) :
    ∃ s : alternatingGroup (Fin 5), s ^ 2 = 1 ∧ s ≠ 1 ∧ s * c * s⁻¹ = c⁻¹ := by
  let p := c.1; have hp3 : p ^ 3 = 1 := congr_arg Subtype.val hc3
  obtain ⟨x, hx⟩ : ∃ x : Fin 5, p x ≠ x := by
    by_contra h; push Not at h; exact hc1 (Subtype.ext (Equiv.Perm.ext h))
  have hx4 : x ≠ 4 := fun h => hx (h ▸ hc4); let y := p x; let z := p y; have hyx : y ≠ x := hx
  have hy4 : y ≠ 4 := fun h => hx4 (p.injective (h.trans hc4.symm))
  have hz_eq : p z = x := by change (p ^ 3) x = x; rw [hp3]; rfl
  have hzy : z ≠ y := fun h => hx (p.injective h); have hzx : z ≠ x := fun h => hx (h ▸ hz_eq)
  have hz4 : z ≠ 4 := fun h => hy4 (p.injective (h.trans hc4.symm))
  obtain ⟨w, -, hw_not⟩ := Finset.not_subset.mp (fun h : (Finset.univ : Finset (Fin 5)) ⊆
      {x, y, z, 4} => by
    have h4 : ({x, y, z, 4} : Finset (Fin 5)).card ≤ 4 := le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        Finset.card_le_two)))
    have := Finset.card_le_card h; rw [Finset.card_univ, Fintype.card_fin] at this; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
  obtain ⟨hwx, hwy, hwz, hw4⟩ := hw_not
  have hxw : x ≠ w := Ne.symm hwx; have hyw : y ≠ w := Ne.symm hwy; have hzw : z ≠ w := Ne.symm hwz
  have h5_all : ∀ a : Fin 5, a = x ∨ a = y ∨ a = z ∨ a = w ∨ a = 4 := fun a => by
    have h5 : ({x, y, z, w, 4} : Finset (Fin 5)).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hyx.symm, hzx.symm, hxw, hx4, hzy.symm, hyw, hy4, hzw, hz4, hw4]
    simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.eq_univ_iff_forall.mp
      (Finset.eq_univ_of_card ({x, y, z, w, 4} : Finset (Fin 5)) (by simp [h5])) a
  have hpw : p w = w := by
    rcases h5_all (p w) with h | h | h | h | h <;> first
      | exact h | exact absurd (p.injective h) hwx | exact absurd (p.injective h) hwy
      | exact absurd (p.injective (h.trans hz_eq.symm)) hwz
      | exact absurd (p.injective (h.trans hc4.symm)) hw4
  let sp : Equiv.Perm (Fin 5) := Equiv.swap x y * Equiv.swap w 4
  have hsx : sp x = y := by simp [sp, Equiv.swap_apply_def, hxw, hx4]
  have hsy : sp y = x := by simp [sp, Equiv.swap_apply_def, hyw, hy4]
  have hsz : sp z = z := by simp [sp, Equiv.swap_apply_def, hzw, hz4, hzx, hzy]
  have hsw : sp w = 4 := by simp [sp, Equiv.swap_apply_def, hx4.symm, hy4.symm]
  have hs4 : sp 4 = w := by simp [sp, Equiv.swap_apply_def, hwx, hwy]
  have hsp_sq : sp ^ 2 = 1 := Equiv.Perm.ext fun a => by
    rcases h5_all a with rfl | rfl | rfl | rfl | rfl <;> simp [sq, hsx, hsy, hsz, hsw, hs4]
  have hconj : sp * p * sp⁻¹ = p⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right (by simpa [sq] using hsp_sq)]
    refine Equiv.Perm.ext fun a => ?_
    rcases h5_all a with rfl | rfl | rfl | rfl | rfl <;> change sp (p (sp _)) = p⁻¹ _
    · rw [hsx, show p y = z from rfl, hsz, Equiv.Perm.inv_eq_iff_eq.mpr hz_eq.symm]
    · rw [hsy, show p x = y from rfl, hsy, Equiv.Perm.inv_eq_iff_eq.mpr rfl]
    · rw [hsz, hz_eq, hsx, Equiv.Perm.inv_eq_iff_eq.mpr rfl]
    · rw [hsw, hc4, hs4, Equiv.Perm.inv_eq_iff_eq.mpr hpw.symm]
    · rw [hs4, hpw, hsw, Equiv.Perm.inv_eq_iff_eq.mpr hc4.symm]
  exact ⟨⟨sp, Equiv.Perm.mem_alternatingGroup.mpr (by
    simp [sp, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hyx.symm, Equiv.Perm.sign_swap hw4])⟩,
    Subtype.ext hsp_sq,
    fun h => hw4 (hs4.symm.trans (congr_fun (congr_arg Equiv.toFun (congr_arg Subtype.val h)) 4)),
    Subtype.ext hconj⟩

private lemma so3_eq_two_mul_proj_sub_one_of_sq_eq_one {s₀ : SO3}
    (hs2 : s₀ ^ 2 = 1) (hs1 : s₀ ≠ 1) {u : Fin 3 → ℝ}
    (hu_mem : u ∈ (rotationAxis hs1).1) (hu_norm : u ⬝ᵥ u = 1) :
    (∀ v : Fin 3 → ℝ, s₀.1 *ᵥ v = (2 * (u ⬝ᵥ v)) • u - v) ∧
      (∀ i j : Fin 3, s₀.1 i j = 2 * u i * u j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  have hu_fix : s₀.1 *ᵥ u = u := (mem_rotationAxis_iff hs1 u).mp hu_mem
  have hspan : Submodule.span ℝ ({u} : Set (Fin 3 → ℝ)) = (rotationAxis hs1).1 :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
      (by rw [finrank_span_singleton (fun h0 => by simp [h0] at hu_norm), (rotationAxis hs1).2])
  have horth_neg : ∀ w : Fin 3 → ℝ, u ⬝ᵥ w = 0 → s₀.1 *ᵥ w = -w := fun w hw => by
    let y := w + s₀.1 *ᵥ w
    have hy_fix : s₀.1 *ᵥ y = y := by rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← Submonoid.coe_mul, ← sq, hs2, OneMemClass.coe_one, Matrix.one_mulVec, add_comm]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ (mem_rotationAxis_iff hs1 y).mpr hy_fix)
    have hy_dot : u ⬝ᵥ y = 0 := by rw [show y = w + s₀.1 *ᵥ w from rfl, dotProduct_add, hw,
      show u ⬝ᵥ (s₀.1 *ᵥ w) = 0 from by
        rw [← hu_fix]; exact (so3_mulVec_dotProduct s₀ u w).trans hw, add_zero]
    rw [← hc, dotProduct_smul, smul_eq_mul, hu_norm, mul_one] at hy_dot
    exact eq_neg_of_add_eq_zero_right (by change y = 0; rw [← hc, hy_dot, zero_smul])
  have hmul : ∀ v : Fin 3 → ℝ, s₀.1 *ᵥ v = (2 * (u ⬝ᵥ v)) • u - v := fun v => by
    let w := v - (u ⬝ᵥ v) • u
    have hw_orth : u ⬝ᵥ w = 0 := by simp [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hu_norm]
    conv_lhs => rw [show v = (u ⬝ᵥ v) • u + w by dsimp [w]; abel]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hu_fix, horth_neg w hw_orth]; dsimp [w]; module
  refine ⟨hmul, fun i j => ?_⟩
  have hij := congr_fun (hmul (Pi.single j 1)) i
  rw [show (s₀.1 *ᵥ Pi.single j (1 : ℝ)) i = s₀.1 i j by simp [Matrix.mulVec_single]] at hij
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct_single, mul_one,
    Pi.single_apply] at hij
  rw [hij, Matrix.one_apply]; by_cases hij' : i = j <;> simp [hij']; ring

private lemma so3_trace_conj (P g : SO3) : (P * g * P⁻¹).1.trace = g.1.trace := by
  change (P.1 * g.1 * P⁻¹.1).trace = g.1.trace
  rw [Matrix.trace_mul_comm (P.1 * g.1) P⁻¹.1, ← Matrix.mul_assoc,
    ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, Matrix.one_mul]

private lemma so3_trace_of_order_2_3_5 {g : SO3} (hg1 : g ≠ 1)
    (hpow : g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 5 = 1) :
    g.1.trace ∈ ({-1, 0, icoPhi, icoPsi} : Set ℝ) := by
  obtain ⟨u, hu_mem, hu_norm⟩ := unitVecOfAxis (rotationAxis hg1)
  obtain ⟨b, hb_norm, hub_orth⟩ := exists_unit_orth u hu_norm
  obtain ⟨hc_norm, hbc_orth, hbc_cross⟩ := cross3_unit_orth u b hu_norm hb_norm hub_orth
  let Q := so3OfUnitPair b (cross3 u b) hb_norm hc_norm hbc_orth
  have hconj_fix : (Q⁻¹ * g * Q).1 *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
    simpa only [one_smul] using so3_inv_conj_mulVec_smul Q g (c := 1)
      (by rw [so3OfUnitPair_mulVec_e2, hbc_cross])
      (by simpa only [one_smul] using (mem_rotationAxis_iff hg1 u).mp hu_mem)
  obtain ⟨θ, hθ⟩ := so3_eq_rotZ_of_mulVec_e2 hconj_fix
  have htr : g.1.trace = 2 * Real.cos θ + 1 := by
    rw [← so3_trace_conj Q⁻¹ g, inv_inv, hθ]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, rotZ_val]; ring
  set c := Real.cos θ; set s := Real.sin θ
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hc_ne1 : c ≠ 1 := fun hc1 => hg1 (by
    have hs0 : s = 0 := sq_eq_zero_iff.mp (by rw [hc1] at hcs; linarith)
    have hrot1 : rotZ θ = 1 := by
      ext i j; rw [rotZ_val, show Real.cos θ = 1 from hc1, show Real.sin θ = 0 from hs0]
      fin_cases i <;> fin_cases j <;> simp
    rw [show g = Q * (Q⁻¹ * g * Q) * Q⁻¹ by group, hθ, hrot1]; group)
  have hconj_pow : ∀ n : ℕ, (Q⁻¹ * g * Q) ^ n = Q⁻¹ * g ^ n * Q := fun n => by
    induction n with | zero => simp | succ n ih => rw [pow_succ, ih]; group
  have hcos_pow : ∀ n : ℕ, g ^ n = 1 → Real.cos ((n : ℝ) * θ) = 1 := fun n hn => by
    have hrot : rotZ ((n : ℝ) * θ) = 1 := by rw [← rotZ_pow, ← hθ, hconj_pow, hn]; simp
    simpa [rotZ_val] using congr_arg (fun A : SO3 => A.1 0 0) hrot
  rw [htr]; change 2 * c + 1 ∈ ({-1, 0, icoPhi, icoPsi} : Set ℝ)
  rcases hpow with h2 | h3 | h5
  · have hcos2 := Real.cos_two_mul θ ▸ (by simpa using hcos_pow 2 h2 : Real.cos (2 * θ) = 1)
    have hfac2 : (c - 1) * (c + 1) = 0 := by linear_combination (1 / 2 : ℝ) * hcos2
    have hc_neg : c = -1 := by
      linarith [(mul_eq_zero.mp hfac2).resolve_left (sub_ne_zero.mpr hc_ne1)]
    simp [hc_neg]; norm_num
  · have hcos3 := Real.cos_three_mul θ ▸ (by simpa using hcos_pow 3 h3 : Real.cos (3 * θ) = 1)
    have hfac3 : (c - 1) * (2 * c + 1) ^ 2 = 0 := by linear_combination hcos3
    have hc_half : 2 * c + 1 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hfac3).resolve_left (sub_ne_zero.mpr hc_ne1))
    simp [hc_half]
  · have hcos5 : Real.cos (5 * θ) = 1 := by simpa using hcos_pow 5 h5
    have h3θ : 3 * θ = 2 * θ + θ := by ring
    rw [show 5 * θ = 2 * θ + 3 * θ by ring, Real.cos_add, h3θ, Real.sin_add, Real.cos_two_mul,
      Real.sin_two_mul, ← h3θ, Real.cos_three_mul] at hcos5
    have hpoly : 16 * c ^ 5 - 20 * c ^ 3 + 5 * c = 1 := by
      linear_combination hcos5 + (2 * c * (4 * c ^ 2 - 1)) * hcs
    have hfac5 : (c - 1) * (4 * c ^ 2 + 2 * c - 1) ^ 2 = 0 := by linear_combination hpoly
    have hquad : 4 * c ^ 2 + 2 * c - 1 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hfac5).resolve_left (sub_ne_zero.mpr hc_ne1))
    have hpp : icoPhi + icoPsi = 1 := by rw [icoPhi_def, icoPsi_def]; ring
    have htr_fac : (2 * c + 1 - icoPhi) * (2 * c + 1 - icoPsi) = 0 := by
      linear_combination hquad - (2 * c + 1) * hpp + icoPhi_mul_psi
    rcases mul_eq_zero.mp htr_fac with h | h <;> simp [sub_eq_zero.mp h]

private lemma ico_trace_triple_classify {a b c : ℝ}
    (ha : a ∈ ({-1, 0, icoPhi, icoPsi} : Set ℝ))
    (hb : b ∈ ({-1, 0, icoPhi, icoPsi} : Set ℝ))
    (hc : c ∈ ({-1, 0, icoPhi, icoPsi} : Set ℝ)) (hsum : a + b + c = 1) :
    (a = 0 ∧ ((b = icoPhi ∧ c = icoPsi) ∨ (b = icoPsi ∧ c = icoPhi))) ∨
    (b = 0 ∧ ((a = icoPhi ∧ c = icoPsi) ∨ (a = icoPsi ∧ c = icoPhi))) ∨
    (c = 0 ∧ ((a = icoPhi ∧ b = icoPsi) ∨ (a = icoPsi ∧ b = icoPhi))) := by
  have hgt : (2.2 : ℝ) < Real.sqrt 5 := by nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]
  have hlt : Real.sqrt 5 < 2.3 := by nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]
  have hphi_lo : (1.6 : ℝ) < icoPhi := by rw [icoPhi_def]; linarith
  have hphi_hi : icoPhi < 1.65 := by rw [icoPhi_def]; linarith
  have hpsi_lo : (-0.65 : ℝ) < icoPsi := by rw [icoPsi_def]; linarith
  have hpsi_hi : icoPsi < -0.6 := by rw [icoPsi_def]; linarith
  have hpp : icoPhi + icoPsi = 1 := by rw [icoPhi_def, icoPsi_def]; ring
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> first | (simp; done) | linarith

private noncomputable def icoR' : SO3 :=
  mkSO3 !![0, 0, -1; 0, -1, 0; -1, 0, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.det_fin_three])

private lemma icoR'_val : icoR'.1 = !![0, 0, -1; 0, -1, 0; -1, 0, 0] := rfl

private lemma icoR'_conj_tetrahedralSO3 :
    tetrahedralSO3.map (MulAut.conj icoR').toMonoidHom = tetrahedralSO3 := by
  have hinv : icoR'⁻¹ = icoR' := inv_eq_of_mul_eq_one_right (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, icoR'_val])
  have hfz : icoR' * octFlipZ * icoR'⁻¹ = flipX := by
    rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
        icoR'_val, octFlipZ_val, flipX_val]
  have hcyc : icoR' * octCycle * icoR'⁻¹ = octCycle⁻¹ := by
    rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
        icoR'_val, octCycle_val, so3_inv_val]
  have hle : tetrahedralSO3.map (MulAut.conj icoR').toMonoidHom ≤ tetrahedralSO3 := by
    rw [Subgroup.map_le_iff_le_comap, tetrahedralSO3_le_iff]; refine ⟨?_, ?_⟩
    · change icoR' * octFlipZ * icoR'⁻¹ ∈ tetrahedralSO3
      rw [hfz]; exact v4Elem_mem_tetrahedralSO3 1
    · change icoR' * octCycle * icoR'⁻¹ ∈ tetrahedralSO3
      rw [hcyc]; exact tetrahedralSO3.inv_mem mem_tetrahedralSO3_gens.2
  have := finite_and_card_tetrahedralSO3.1
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [nat_card_map_conj])

private lemma trace_v4_mul_refl (u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1)
    (s : SO3) (hs : ∀ i j : Fin 3, s.1 i j = 2 * u i * u j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) :
    (flipX * s).1.trace = 4 * u 0 ^ 2 - 1 ∧ (flipY * s).1.trace = 4 * u 1 ^ 2 - 1 ∧
    (octFlipZ * s).1.trace = 4 * u 2 ^ 2 - 1 := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hu
  have h00 := hs 0 0; have h11 := hs 1 1; have h22 := hs 2 2
  simp only [Matrix.one_apply_eq] at h00 h11 h22
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three,
      Submonoid.coe_mul, Matrix.mul_apply, flipX_val, flipY_val, octFlipZ_val,
      h00, h11, h22] <;> norm_num <;> linarith [hu']

private lemma icoS0_eq_of_u {u : Fin 3 → ℝ}
    (hsum : u 0 + u 1 + u 2 = 0) (hu0 : 4 * u 0 ^ 2 - 1 = icoPsi)
    (hu2 : 4 * u 2 ^ 2 - 1 = icoPhi) (hy : u 1 = -1 / 2) :
    ∀ i j : Fin 3, 2 * u i * u j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = icoS0.1 i j := by
  have hgt : (2.2 : ℝ) < Real.sqrt 5 := by nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]
  have hlt : Real.sqrt 5 < 2.3 := by nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]
  have hphi_lo : (1.6 : ℝ) < icoPhi := by rw [icoPhi_def]; linarith
  have hpsi_hi : icoPsi < -0.6 := by rw [icoPsi_def]; linarith
  have hpp : icoPhi + icoPsi = 1 := by rw [icoPhi_def, icoPsi_def]; ring
  have hpm : icoPsi * icoPhi = -1 := mul_comm icoPsi icoPhi ▸ icoPhi_mul_psi
  have hx_sq : (u 0 - icoPsi / 2) * (u 0 + icoPsi / 2) = 0 := by
    have hq := icoPsi_sq; linear_combination (1 / 4 : ℝ) * hu0 - (1 / 4 : ℝ) * hq
  have hz_sq : (u 2 - icoPhi / 2) * (u 2 + icoPhi / 2) = 0 := by
    have hq := icoPhi_sq; linear_combination (1 / 4 : ℝ) * hu2 - (1 / 4 : ℝ) * hq
  rcases mul_eq_zero.mp hx_sq with hx | hx <;> rcases mul_eq_zero.mp hz_sq with hz | hz
  · intro i j; rw [icoS0_eq]; fin_cases i <;> fin_cases j <;>
      simp [sub_eq_zero.mp hx, hy, sub_eq_zero.mp hz, Submonoid.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_three, icoRot3_val, octCycle_val, octFlipZ_val] <;>
      ring_nf <;> linarith [icoPsi_sq, icoPhi_sq, icoPhi_mul_psi, hpm, hpp]
  all_goals linarith

private lemma icosahedral_conjugacy (G : Subgroup SO3) [Finite G]
    (heq : Nonempty (G ≃* alternatingGroup (Fin 5))) :
    ∃ P : SO3, G.map (MulAut.conj P).toMonoidHom = icosahedralSO3 := by
  obtain ⟨φ⟩ := heq
  let H₀ := alternatingFin5Stab4Subgroup.comap φ.toMonoidHom; let H := H₀.map G.subtype
  have hfinH := Finite.of_equiv H₀
    (Subgroup.equivMapOfInjective H₀ G.subtype G.subtype_injective).toEquiv
  let eH₀ : H₀ ≃* alternatingFin5Stab4Subgroup :=
    { toFun := fun g => ⟨φ g.1, g.2⟩, invFun := fun σ => ⟨φ.symm σ.1, by simp [H₀, σ.2]⟩,
      left_inv := fun g => Subtype.ext (φ.symm_apply_apply g.1),
      right_inv := fun σ => Subtype.ext (φ.apply_symm_apply σ.1),
      map_mul' := fun a b => Subtype.ext (φ.map_mul a.1 b.1) }
  obtain ⟨P₁, hP₁⟩ := tetrahedral_conjugacy H ⟨(Subgroup.equivMapOfInjective H₀ G.subtype
    G.subtype_injective).symm.trans (eH₀.trans alternatingFin5Stab4Equiv)⟩
  let G' := G.map (MulAut.conj P₁).toMonoidHom; have hfinG' := finite_map_conj G P₁
  have htet_le : tetrahedralSO3 ≤ G' := by
    rw [← hP₁]; rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩; exact ⟨a.1, a.2, rfl⟩
  let eMap := Subgroup.equivMapOfInjective G (MulAut.conj P₁).toMonoidHom (MulAut.conj P₁).injective
  let ψ : G' ≃* alternatingGroup (Fin 5) := eMap.symm.trans φ
  have hoc_G' : octCycle ∈ G' := htet_le mem_tetrahedralSO3_gens.2
  let c := ψ ⟨octCycle, hoc_G'⟩
  have hc4 : (c : Equiv.Perm (Fin 5)) 4 = 4 := by
    rcases hP₁.symm ▸ mem_tetrahedralSO3_gens.2 with ⟨_, ⟨a, ha, rfl⟩, ha_eq⟩
    have hpre := eMap.injective (by rw [MulEquiv.apply_symm_apply]; exact Subtype.ext ha_eq.symm :
      eMap (eMap.symm ⟨octCycle, hoc_G'⟩) = eMap a)
    change (φ (eMap.symm ⟨octCycle, hoc_G'⟩) : Equiv.Perm (Fin 5)) 4 = 4; rw [hpre]; exact ha
  have hc3 : c ^ 3 = 1 := by
    dsimp [c]; rw [← map_pow]; convert map_one ψ; exact Subtype.ext oct_gens_props.2.2.1
  have hc1 : c ≠ 1 := fun h => oct_gens_props.2.2.2.1
    (congr_arg Subtype.val (ψ.injective (h.trans (map_one ψ).symm)))
  obtain ⟨σs, hσs2, hσs1, hσs_conj⟩ := alternating_fin5_exists_inv_of_order3 c hc4 hc3 hc1
  let s₀_G' := ψ.symm σs; let s₀ := s₀_G'.1; have hs₀_mem := s₀_G'.2
  have hs₀_sq : s₀ ^ 2 = 1 := congr_arg Subtype.val
    (by simpa [map_pow] using congr_arg ψ.symm hσs2 : ψ.symm σs ^ 2 = 1)
  have hs₀_ne1 : s₀ ≠ 1 := fun h =>
    hσs1 (by have h1 : s₀_G' = 1 := Subtype.ext h; simpa [s₀_G'] using congr_arg ψ h1)
  have hs₀_conj : s₀ * octCycle * s₀⁻¹ = octCycle⁻¹ := by
    have h1 := congr_arg ψ.symm hσs_conj; rw [map_mul, map_mul, map_inv, map_inv] at h1
    dsimp [c] at h1; rw [MulEquiv.symm_apply_apply] at h1; exact congr_arg Subtype.val h1
  have hs₀_not_tet : s₀ ∉ tetrahedralSO3 := fun hmem => by
    obtain ⟨i, hi⟩ := tetrahedralSO3_sq_eq_one_mem_v4 hmem hs₀_sq
    have h01 := congr_arg (fun A : SO3 => A.1 0 1) hs₀_conj
    rw [hi, inv_eq_of_mul_eq_one_right (by simpa [sq] using v4Elem_sq i)] at h01
    fin_cases i <;> simp [Submonoid.coe_mul, Matrix.mul_apply,
      v4Elem_entry, octCycle_val, so3_inv_val] at h01
  obtain ⟨u, hu_mem, hu_norm⟩ := unitVecOfAxis (rotationAxis hs₀_ne1)
  obtain ⟨hs₀_mul, hs₀_entry⟩ :=
    so3_eq_two_mul_proj_sub_one_of_sq_eq_one hs₀_sq hs₀_ne1 hu_mem hu_norm
  have hu_sum0 : u 0 + u 1 + u 2 = 0 := by
    let ones : Fin 3 → ℝ := ![1, 1, 1]
    have hones : octCycle.1 *ᵥ ones = ones := by ext i; fin_cases i <;>
      simp [ones, octCycle_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hones_inv : octCycle⁻¹.1 *ᵥ ones = ones := by
      conv_lhs => rw [← hones]
      rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
        OneMemClass.coe_one, Matrix.one_mulVec]
    have hsc : octCycle * s₀ = s₀ * octCycle⁻¹ := by
      rw [← hs₀_conj, show s₀ * (s₀ * octCycle * s₀⁻¹) = s₀ ^ 2 * octCycle * s₀⁻¹ by
        rw [sq]; group, hs₀_sq, one_mul, inv_eq_of_mul_eq_one_right (by simpa [sq] using hs₀_sq)]
    have hfix_s : octCycle.1 *ᵥ (s₀.1 *ᵥ ones) = s₀.1 *ᵥ ones := by
      rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, hsc, Submonoid.coe_mul,
        ← Matrix.mulVec_mulVec, hones_inv]
    rw [hs₀_mul ones, Matrix.mulVec_sub, Matrix.mulVec_smul, hones] at hfix_s
    by_contra hsum0
    have hdot0 : u ⬝ᵥ ones ≠ 0 := fun h => hsum0 (by
      simpa [ones, dotProduct, Fin.sum_univ_three, add_assoc] using h)
    have hu_fix : octCycle.1 *ᵥ u = u := smul_right_injective (Fin 3 → ℝ)
      (mul_ne_zero two_ne_zero hdot0) (sub_left_injective hfix_s)
    have hu20 : u 2 = u 0 := by
      simpa [octCycle_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hu_fix 0
    have hu01 : u 0 = u 1 := by
      simpa [octCycle_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hu_fix 1
    have hcomm : s₀ * octCycle = octCycle * s₀ := Subtype.ext (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Submonoid.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_three, hs₀_entry, octCycle_val, hu20, hu01])
    have h01 := congr_arg (fun A : SO3 => A.1 0 1)
      (by rw [← hs₀_conj, hcomm, mul_inv_cancel_right] : octCycle = octCycle⁻¹)
    simp [octCycle_val, so3_inv_val] at h01
  have htr_mem : ∀ g ∈ G', g ≠ 1 → g.1.trace ∈ ({-1, 0, icoPhi, icoPsi} : Set ℝ) :=
    fun g hg hg1 => so3_trace_of_order_2_3_5 hg1 (by
      have hp : ∀ n : ℕ, (ψ ⟨g, hg⟩) ^ n = 1 → g ^ n = 1 := fun n hn => congr_arg Subtype.val
        (by simpa [map_pow] using congr_arg ψ.symm hn : (⟨g, hg⟩ : G') ^ n = 1)
      rcases alternating_fin5_order (ψ ⟨g, hg⟩) with h | h | h
      exacts [Or.inl (hp 2 h), Or.inr (Or.inl (hp 3 h)), Or.inr (Or.inr (hp 5 h))])
  obtain ⟨ht0, ht1, ht2⟩ := trace_v4_mul_refl u hu_norm s₀ hs₀_entry
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hu_norm
  have hprod_ne1 : ∀ i : Fin 4, v4Elem i * s₀ ≠ 1 := fun i h1 => hs₀_not_tet
    ((eq_inv_of_mul_eq_one_right h1) ▸ tetrahedralSO3.inv_mem (v4Elem_mem_tetrahedralSO3 i))
  have htm : ∀ i : Fin 4, i ≠ 0 →
      (v4Elem i * s₀).1.trace ∈ ({-1, 0, icoPhi, icoPsi} : Set ℝ) := fun i _ =>
    htr_mem _ (G'.mul_mem (htet_le (v4Elem_mem_tetrahedralSO3 i)) hs₀_mem) (hprod_ne1 i)
  have hconj_tet_cyc : ∀ Q ∈ tetrahedralSO3,
      tetrahedralSO3.map (MulAut.conj Q).toMonoidHom = tetrahedralSO3 := fun Q hQ =>
    have := finite_and_card_tetrahedralSO3.1
    Subgroup.eq_of_le_of_card_ge (fun _ ⟨w, hw, hw'⟩ => hw' ▸ tetrahedralSO3.mul_mem
      (tetrahedralSO3.mul_mem hQ hw) (tetrahedralSO3.inv_mem hQ)) (by rw [nat_card_map_conj])
  have hoc_mem := mem_tetrahedralSO3_gens.2
  have hstep1 : ∃ Q₁ : SO3, tetrahedralSO3.map (MulAut.conj Q₁).toMonoidHom = tetrahedralSO3 ∧
      let u₁ := Q₁.1 *ᵥ u; u₁ 0 + u₁ 1 + u₁ 2 = 0 ∧ 4 * u₁ 1 ^ 2 - 1 = 0 ∧
      ((4 * u₁ 0 ^ 2 - 1 = icoPhi ∧ 4 * u₁ 2 ^ 2 - 1 = icoPsi) ∨
       (4 * u₁ 0 ^ 2 - 1 = icoPsi ∧ 4 * u₁ 2 ^ 2 - 1 = icoPhi)) := by
    rcases ico_trace_triple_classify (ht0 ▸ htm 1 (by decide)) (ht1 ▸ htm 2 (by decide))
      (ht2 ▸ htm 3 (by decide)) (by linarith [hu_sq]) with ⟨h0, h12⟩ | ⟨h1, h02⟩ | ⟨h2, h01⟩
    · refine ⟨octCycle, hconj_tet_cyc octCycle hoc_mem, ?_⟩
      rw [show octCycle.1 *ᵥ u = ![u 2, u 0, u 1] by ext i; fin_cases i <;>
        simp [octCycle_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
      exact ⟨by simp; linarith, by simpa using h0,
        by rcases h12 with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> [right; left] <;> simp [hb, hc]⟩
    · refine ⟨1, by ext x; simp, by simpa using ⟨hu_sum0, h1, h02⟩⟩
    · refine ⟨octCycle⁻¹, hconj_tet_cyc octCycle⁻¹ (tetrahedralSO3.inv_mem hoc_mem), ?_⟩
      rw [show (octCycle⁻¹).1 *ᵥ u = ![u 1, u 2, u 0] by ext i; fin_cases i <;>
        simp [octCycle_val, so3_inv_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
      exact ⟨by simp; linarith, by simpa using h2,
        by rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [right; left] <;> simp [ha, hb]⟩
  obtain ⟨Q₁, hQ₁_tet, hu₁_sum, hu₁_1, hu₁_02⟩ := hstep1; let u₁ := Q₁.1 *ᵥ u
  have hstep2 : ∃ Q₂ : SO3, tetrahedralSO3.map (MulAut.conj Q₂).toMonoidHom = tetrahedralSO3 ∧
      let u₂ := Q₂.1 *ᵥ u₁; u₂ 0 + u₂ 1 + u₂ 2 = 0 ∧ 4 * u₂ 0 ^ 2 - 1 = icoPsi ∧
      4 * u₂ 1 ^ 2 - 1 = 0 ∧ 4 * u₂ 2 ^ 2 - 1 = icoPhi := by
    rcases hu₁_02 with ⟨h0p, h2s⟩ | ⟨h0s, h2p⟩
    · refine ⟨icoR', icoR'_conj_tetrahedralSO3, ?_⟩
      rw [show icoR'.1 *ᵥ u₁ = ![-u₁ 2, -u₁ 1, -u₁ 0] by ext i; fin_cases i <;>
        simp [icoR'_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
      exact ⟨by simp; linarith, by simpa using h2s, by simpa using hu₁_1, by simpa using h0p⟩
    · refine ⟨1, by ext x; simp, by simpa using ⟨hu₁_sum, h0s, hu₁_1, h2p⟩⟩
  obtain ⟨Q₂, hQ₂_tet, hu₂_sum, hu₂_0, hu₂_1, hu₂_2⟩ := hstep2
  let Q := Q₂ * Q₁; let P := Q * P₁; let G'' := G.map (MulAut.conj P).toMonoidHom
  have hG''_eq : G'' = G'.map (MulAut.conj Q).toMonoidHom := by rw [map_conj_map_conj]
  let s₂ := Q * s₀ * Q⁻¹; let u₂ := Q.1 *ᵥ u
  have hu₂_eq : u₂ = Q₂.1 *ᵥ u₁ := by simp [u₂, u₁, Q, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  have htet_le_G'' : tetrahedralSO3 ≤ G'' := by
    rw [hG''_eq, show tetrahedralSO3 = tetrahedralSO3.map (MulAut.conj Q).toMonoidHom by
      rw [← map_conj_map_conj, hQ₁_tet, hQ₂_tet]]; exact Subgroup.map_mono htet_le
  have hs₂_mem : s₂ ∈ G'' := by rw [hG''_eq]; exact ⟨s₀, hs₀_mem, rfl⟩
  have hs₂_entry : ∀ i j : Fin 3,
      s₂.1 i j = 2 * u₂ i * u₂ j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    have hs₂_sq : s₂ ^ 2 = 1 := by
      rw [show s₂ ^ 2 = Q * s₀ ^ 2 * Q⁻¹ by dsimp [s₂]; rw [sq, sq]; group, hs₀_sq]; group
    have hs₂_ne1 : s₂ ≠ 1 := fun h => hs₀_ne1
      (by rw [show s₀ = Q⁻¹ * s₂ * Q by dsimp [s₂]; group, h]; group)
    exact (so3_eq_two_mul_proj_sub_one_of_sq_eq_one hs₂_sq hs₂_ne1
      ((mem_rotationAxis_iff hs₂_ne1 u₂).mpr
        (so3_conj_mulVec_fix ((mem_rotationAxis_iff hs₀_ne1 u).mp hu_mem)))
      ((so3_mulVec_dotProduct Q u u).trans hu_norm)).2
  have hy_cases : u₂ 1 = -1 / 2 ∨ u₂ 1 = 1 / 2 := by
    have hq : 4 * u₂ 1 ^ 2 - 1 = 0 := hu₂_eq ▸ hu₂_1
    rcases mul_eq_zero.mp (by linear_combination (1 / 4 : ℝ) * hq :
      (u₂ 1 + 1 / 2) * (u₂ 1 - 1 / 2) = 0) with h | h <;> [left; right] <;> linarith
  have hs₂_eq_icoS0 : s₂ = icoS0 := by
    rw [← hu₂_eq] at hu₂_sum hu₂_0 hu₂_2; ext i j; rw [hs₂_entry i j]
    rcases hy_cases with hy | hy
    · exact icoS0_eq_of_u hu₂_sum hu₂_0 hu₂_2 hy i j
    · simpa [neg_mul, mul_neg, neg_neg] using icoS0_eq_of_u (u := -u₂)
        (by simp; linarith) (by simp [hu₂_0]) (by simp [hu₂_2]) (by simp [hy]; ring) i j
  have hico_le : icosahedralSO3 ≤ G'' := by
    rw [icosahedralSO3_le_iff]; refine ⟨htet_le_G'' mem_tetrahedralSO3_gens.1, ?_⟩
    rw [icoRot3_eq_icoS0_mul]; exact G''.mul_mem (G''.mul_mem (hs₂_eq_icoS0 ▸ hs₂_mem)
      (htet_le_G'' mem_tetrahedralSO3_gens.1)) (G''.inv_mem (htet_le_G'' hoc_mem))
  have := finite_map_conj G P; have := finite_and_card_tetrahedralSO3.1
  have := Finite.of_injective (Subgroup.inclusion hico_le) (Subgroup.inclusion_injective _)
  have hne12 : Nat.card icosahedralSO3 ≠ 12 := fun h12 => icoS0_not_mem_tetrahedralSO3
    ((Subgroup.eq_of_le_of_card_ge tetrahedralSO3_le_icosahedralSO3
      (by rw [finite_and_card_tetrahedralSO3.2, h12])).symm ▸ icoS0_mem_icosahedralSO3)
  have hdvd12 : 12 ∣ Nat.card icosahedralSO3 := finite_and_card_tetrahedralSO3.2 ▸
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe tetrahedralSO3_le_icosahedralSO3).toEquiv) ▸
      Subgroup.card_subgroup_dvd_card _
  have hcardG'' : Nat.card G'' = 60 := by
    rw [nat_card_map_conj, Nat.card_congr φ.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    norm_num [Nat.factorial]
  have hdvd60 : Nat.card icosahedralSO3 ∣ 60 := hcardG'' ▸
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hico_le).toEquiv) ▸
      Subgroup.card_subgroup_dvd_card _
  obtain ⟨q, hq⟩ := hdvd12; rw [hq] at hdvd60 hne12; obtain ⟨k, hk⟩ := hdvd60
  have hq5 : q = 5 := ((Nat.dvd_prime Nat.prime_five).mp ⟨k, by linarith⟩).resolve_left
    fun hq1 => hne12 (by rw [hq1, mul_one])
  exact ⟨P, (Subgroup.eq_of_le_of_card_ge hico_le (by rw [hcardG'', hq, hq5])).symm⟩

/-! ### Section 7: Master Classification Theorem -/

/-- **Klein's classification of finite subgroups of $\mathrm{SO}_3(\mathbb{R})$**
(`Section 5`, `lines 498–548`). Every finite subgroup $G \le \mathrm{SO}_3(\mathbb{R})$ is
$\mathrm{SO}_3(\mathbb{R})$-conjugate to the canonical subgroup `t.subgroup` and abstractly
isomorphic to `t.Carrier` for some `t : SO3FiniteType`. -/
theorem so3_finite_subgroup_classification (G : Subgroup SO3) [Finite G] :
    ∃ t : SO3FiniteType,
      (∃ P : SO3, G.map (MulAut.conj P).toMonoidHom = t.subgroup) ∧
      Nonempty (G ≃* t.Carrier) := by
  classical
  by_cases hG : Nontrivial G
  · have hG2 : 2 ≤ Nat.card G := Nat.succ_le_of_lt Finite.one_lt_card
    let Ω := Quotient (MulAction.orbitRel G (axisSet G))
    let Ω₁ := {c : Ω // (axisFixSubgroup G c.out.1).relIndex (axisStabilizer G c.out.1) = 1}
    let Ω₂ := {c : Ω // (axisFixSubgroup G c.out.1).relIndex (axisStabilizer G c.out.1) = 2}
    let r₀ := Fintype.card Ω₁; let s₀ := Fintype.card Ω₂
    let e₁ : Ω₁ ≃ Fin r₀ := Fintype.equivFin Ω₁; let e₂ : Ω₂ ≃ Fin s₀ := Fintype.equivFin Ω₂
    let mkq : axisSet G → Ω := Quotient.mk _
    have horb_of_eq : ∀ {p : Ω → Prop} {y : axisSet G} {w : {c : Ω // p c}} (hp : p (mkq y)),
        (⟨mkq y, hp⟩ : {c : Ω // p c}) = w → y ∈ MulAction.orbit G w.1.out :=
      fun _ h => Quotient.exact ((congr_arg Subtype.val h).trans (Quotient.out_eq _).symm)
    let f₁ : ℕ → ℕ := fun i =>
      if hi : i < r₀ then Nat.card (axisFixSubgroup G (e₁.symm ⟨i, hi⟩).1.out.1) else 2
    let f₂ : ℕ → ℕ := fun j =>
      if hj : j < s₀ then Nat.card (axisFixSubgroup G (e₂.symm ⟨j, hj⟩).1.out.1) else 2
    have hf₁v : ∀ i (hi : i < r₀),
        f₁ i = Nat.card (axisFixSubgroup G (e₁.symm ⟨i, hi⟩).1.out.1) :=
      fun _ _ => by dsimp only [f₁]; split_ifs; rfl
    have hf₂v : ∀ j (hj : j < s₀),
        f₂ j = Nat.card (axisFixSubgroup G (e₂.symm ⟨j, hj⟩).1.out.1) :=
      fun _ _ => by dsimp only [f₂]; split_ifs; rfl
    have hf₁ : ∀ i < r₀, 2 ≤ f₁ i :=
      fun i hi => hf₁v i hi ▸ two_le_card_axisFixSubgroup_of_mem_axisSet (e₁.symm ⟨i, hi⟩).1.out.2
    have hf₂ : ∀ j < s₀, 2 ≤ f₂ j :=
      fun j hj => hf₂v j hj ▸ two_le_card_axisFixSubgroup_of_mem_axisSet (e₂.symm ⟨j, hj⟩).1.out.2
    have hdvd₀ : ∀ k < r₀ + s₀, (if k < r₀ then f₁ k else 2 * f₂ (k - r₀)) ∣ Nat.card G := by
      intro k hk; split_ifs with hkr
      · have h1 := card_axisStabilizer_eq_of_relIndex (e₁.symm ⟨k, hkr⟩).2
        rw [one_mul] at h1; rw [hf₁v k hkr, ← h1]; exact Subgroup.card_subgroup_dvd_card _
      · rw [hf₂v (k - r₀) (by omega),
          ← card_axisStabilizer_eq_of_relIndex (e₂.symm ⟨k - r₀, by omega⟩).2]
        exact Subgroup.card_subgroup_dvd_card _
    have heq₀ := klein_orbit_rational_eq G e₁ e₂ f₁ f₂ hf₁v hf₂v
    rcases klein_orbit_type_cases hG2 hf₁ hf₂ hdvd₀ heq₀ with h10 | h11 | h03
    · obtain ⟨hr1, hs0⟩ := Prod.mk.inj h10
      simp only [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, mul_zero,
        add_zero, hr1, hs0] at heq₀
      have hg₀ := klein_diophantine_one_zero hG2 (hf₁ 0 (by omega)) heq₀
      rw [hf₁v 0 (by omega)] at hg₀; let x₀ := (e₁.symm ⟨0, by omega⟩).1.out
      have hG1 : 1 ≤ Nat.card G := by omega
      refine ⟨.cyclic (Nat.card G) hG1, cyclic_conjugacy G hG2 x₀ hg₀, ?_⟩
      exact case_one_zero G x₀ hg₀
    · obtain ⟨hr1, hs1⟩ := Prod.mk.inj h11
      simp only [Finset.sum_range_one, hr1, hs1] at heq₀
      have hsol := klein_diophantine_one_one hG2 (hf₁ 0 (by omega)) (hf₂ 0 (by omega)) heq₀
      let c₁ : Ω₁ := e₁.symm ⟨0, by omega⟩; let c₂ : Ω₂ := e₂.symm ⟨0, by omega⟩
      have horb_cover : ∀ y : axisSet G,
          y ∈ MulAction.orbit G c₁.1.out ∨ y ∈ MulAction.orbit G c₂.1.out := fun y => by
        have hmem := relIndex_axisFixSubgroup_axisStabilizer G (mkq y).out.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h1 | h2
        · exact Or.inl (horb_of_eq h1 (e₁.injective (Fin.ext (by omega))))
        · exact Or.inr (horb_of_eq h2 (e₂.injective (Fin.ext (by omega))))
      rcases hsol with ⟨hg₁_eq, hcard_eq⟩ | ⟨hg₁_eq, _, hcard_eq⟩ <;>
        rw [hf₁v 0 (by omega)] at hg₁_eq
      · have hf2_eq := (hf₂v 0 (by omega)).symm
        obtain ⟨hm3, hodd, hequiv⟩ := case_one_one_dihedral G (hf₂ 0 (by omega)) hcard_eq
          c₁.1.out c₂.1.out c₁.2 hg₁_eq c₂.2 hf2_eq horb_cover
        exact ⟨.dihedralOdd (f₂ 0) hm3 hodd,
          dihedral_conjugacy G (by omega) hcard_eq c₂.1.out c₂.2 hf2_eq, hequiv⟩
      · have hequiv := case_one_one_tetrahedral G hcard_eq c₁.1.out c₁.2 hg₁_eq
        exact ⟨.tetrahedral, tetrahedral_conjugacy G hequiv, hequiv⟩
    · obtain ⟨hr0, hs3⟩ := Prod.mk.inj h03
      let val : Ω₂ → ℕ := fun u => Nat.card (axisFixSubgroup G u.1.out.1)
      have hval_ge2 : ∀ u : Ω₂, 2 ≤ val u :=
        fun u => two_le_card_axisFixSubgroup_of_mem_axisSet u.1.out.2
      have hne_e2 : ∀ {a b : ℕ} (ha : a < s₀) (hb : b < s₀), a ≠ b →
          e₂.symm ⟨a, ha⟩ ≠ e₂.symm ⟨b, hb⟩ :=
        fun _ _ hab h => hab (by simpa using congr_arg (fun z => (e₂ z).1) h)
      obtain ⟨w₁, w₂, w₃, hw₁₂, hw₁₃, hw₂₃, hle₁₂, hle₂₃, _⟩ := exists_sorted_triple_of_three
        (e₂.symm ⟨0, by omega⟩) (e₂.symm ⟨1, by omega⟩) (e₂.symm ⟨2, by omega⟩) val
        (hne_e2 _ _ (by omega)) (hne_e2 _ _ (by omega)) (hne_e2 _ _ (by omega))
      have heq_sorted : (1 : ℚ) = 1 / (Nat.card G : ℚ) + (1 / 2 : ℚ) *
          ((1 - 1 / (val w₁ : ℚ)) + (1 - 1 / (val w₂ : ℚ)) + (1 - 1 / (val w₃ : ℚ))) := by
        simp only [hr0, hs3, Finset.range_zero, Finset.sum_empty, add_zero,
          Finset.sum_range_succ] at heq₀
        rw [hf₂v 0 (by omega), hf₂v 1 (by omega), hf₂v 2 (by omega)] at heq₀; linarith
      have horb_cover : ∀ y : axisSet G, y ∈ MulAction.orbit G w₁.1.out ∨
          y ∈ MulAction.orbit G w₂.1.out ∨ y ∈ MulAction.orbit G w₃.1.out := fun y => by
        have hmem := relIndex_axisFixSubgroup_axisStabilizer G (mkq y).out.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h1 | h2
        · exfalso; have h : 0 < r₀ := Fintype.card_pos_iff.mpr ⟨(⟨mkq y, h1⟩ : Ω₁)⟩; omega
        · have hcard3 : ({w₁, w₂, w₃} : Finset Ω₂).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hw₁₂, hw₁₃]),
              Finset.card_insert_of_notMem (by simp [hw₂₃]), Finset.card_singleton]
          have hc_or : (⟨mkq y, h2⟩ : Ω₂) = w₁ ∨ (⟨mkq y, h2⟩ : Ω₂) = w₂ ∨
              (⟨mkq y, h2⟩ : Ω₂) = w₃ := by
            simpa [Finset.mem_insert, Finset.mem_singleton] using Finset.eq_univ_iff_forall.mp
              (Finset.eq_univ_of_card ({w₁, w₂, w₃} : Finset Ω₂) (by omega)) ⟨mkq y, h2⟩
          exact hc_or.elim (fun h => Or.inl (horb_of_eq h2 h)) fun h =>
            h.elim (fun h => Or.inr (Or.inl (horb_of_eq h2 h)))
              (fun h => Or.inr (Or.inr (horb_of_eq h2 h)))
      have hdisj : ∀ a b : Ω₂, a ≠ b →
          Disjoint (MulAction.orbit G a.1.out) (MulAction.orbit G b.1.out) := fun a b hab =>
        Set.disjoint_left.mpr fun y hya hyb => hab (Subtype.ext (by
          rw [← Quotient.out_eq a.1, ← Quotient.sound hya, Quotient.sound hyb, Quotient.out_eq]))
      obtain ⟨hw₁, hg₂, hcard⟩ | ⟨hw₁, hg₂, hg₃, hcard⟩ | ⟨hw₁, hg₂, hg₃, hcard⟩ |
          ⟨hw₁, hg₂, hg₃, hcard⟩ :=
        klein_diophantine_zero_three hG2 (hval_ge2 w₁) hle₁₂ hle₂₃ heq_sorted
      · obtain ⟨heven, hequiv⟩ := case_zero_three_dihedral G (hval_ge2 w₃) hcard
          w₁.1.out w₂.1.out w₃.1.out hw₁ hg₂ w₃.2 rfl horb_cover (hdisj w₁ w₂ hw₁₂)
        exact ⟨.dihedralEven (val w₃) (hval_ge2 w₃) heven,
          dihedral_conjugacy G (hval_ge2 w₃) hcard w₃.1.out w₃.2 rfl, hequiv⟩
      · exact False.elim (case_zero_three_two_three_three_absurd G hcard
          w₁.1.out w₂.1.out w₃.1.out hw₁ w₂.2 hg₂ w₃.2 hg₃ horb_cover (hdisj w₂ w₃ hw₂₃))
      · have hequiv := case_zero_three_octahedral G hcard
          w₁.1.out w₂.1.out w₃.1.out hw₁ w₂.2 hg₂ hg₃ horb_cover
        exact ⟨.octahedral, octahedral_conjugacy G hequiv, hequiv⟩
      · have hequiv := case_zero_three_icosahedral G hcard
          w₁.1.out w₂.1.out w₃.1.out w₁.2 hw₁ w₂.2 hg₂ w₃.2 hg₃ horb_cover
        exact ⟨.icosahedral, icosahedral_conjugacy G hequiv, hequiv⟩
  · rw [not_nontrivial_iff_subsingleton] at hG
    have := finite_cyclicSO3 1 (le_refl 1)
    have hbot : G = ⊥ :=
      eq_bot_iff.mpr fun g hg => congr_arg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : G) 1)
    let _ : Subsingleton (SO3FiniteType.cyclic 1 (le_refl 1)).Carrier :=
      inferInstanceAs (Subsingleton (Multiplicative (ZMod 1)))
    exact ⟨.cyclic 1 (le_refl 1), ⟨1, by
      rw [hbot, Subgroup.map_bot, subgroup_cyclic,
        Subgroup.eq_bot_of_card_eq _ (nat_card_cyclicSO3 1 (le_refl 1))]⟩,
      ⟨MulEquiv.ofBijective (1 : G →* _)
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩⟩⟩

/-- Direct consequence of Klein's classification: every finite subgroup of
$\mathrm{SO}_3(\mathbb{R})$ is cyclic, dihedral, or has cardinality $12$, $24$, or $60$. -/
theorem so3_finite_subgroup_order_or_cyclic_dihedral (G : Subgroup SO3) [Finite G] :
    IsCyclic G ∨
      (∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃* DihedralGroup m)) ∨
      Nat.card G ∈ ({12, 24, 60} : Set ℕ) := by
  obtain ⟨t, _, ⟨φ⟩⟩ := so3_finite_subgroup_classification G
  have hcard : Nat.card G = t.order :=
    (Nat.card_congr φ.toEquiv).trans (SO3FiniteType.nat_card_carrier t)
  cases t with
  | cyclic m hm =>
    left; have : NeZero m := ⟨by omega⟩; let φ' : G ≃* Multiplicative (ZMod m) := φ
    exact isCyclic_of_surjective φ'.symm φ'.symm.surjective
  | dihedralOdd m _ _ | dihedralEven m _ _ => exact Or.inr (Or.inl ⟨m, by omega, ⟨φ⟩⟩)
  | tetrahedral => exact Or.inr (Or.inr (by rw [hcard, order_platonic.1]; simp))
  | octahedral => exact Or.inr (Or.inr (by rw [hcard, order_platonic.2.1]; simp))
  | icosahedral => exact Or.inr (Or.inr (by rw [hcard, order_platonic.2.2]; simp))

end Papers.arxiv_2305_00722
