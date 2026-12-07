module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Khalil Shivji, "Polynomial
   representation of additive cyclic codes and new quantum codes", arXiv:2301.00753 (v1),
   https://arxiv.org/abs/2301.00753. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00753.QuantumStabilizer

import Mathlib.Algebra.CharP.Two

/-!
# Puncturing Pure Quantum Codes and Nearly Self-Orthogonal Binary Construction

Formalization of Theorem 2.2(2) and Theorem 5.1 of Dastbasteh and Shivji (`arXiv:2301.00753v1`):

1. **`QuantumStabilizerCode.puncturePure` (Theorem 2.2(2))**:
   Puncturing a pure `[[n, k, d]]_p` quantum stabilizer code with `n, d ≥ 2` at a coordinate in the
   support of a minimum-weight vector in `S^{⊥_s}` produces a pure `[[n - 1, k + 1, d - 1]]_p`
   quantum stabilizer code.
2. **`quantumStabilizerCodeOfNearlySelfOrthogonal` (Theorem 5.1)**:
   Extending a symplectic isometry on a hyperbolic complement of `(C^{⊥_s} ∩ C)` inside `C^{⊥_s}`
   produces an `[[n + r, k + r - n, d]]_2` binary quantum stabilizer code with
   `2 * r = 2 * n - k - dim_{𝔽_2}(C ∩ C^{⊥_s})` and `min {d(C), d(C + C^{⊥_s}) + 1} ≤ d`.

## Main declarations

* `QuantumStabilizerCode.puncturePure`: Theorem 2.2(2).
* `quantumStabilizerCodeOfNearlySelfOrthogonal`: Theorem 5.1.

## Source correspondence

* `AdditiveCyclicCodes_Dastbasteh-Shivji.tex` (`arXiv:2301.00753v1`):
  Section 2, Theorem 2.2(2) (line 174), and Section 5, Theorem 5.1 (lines 672–675).
-/

public section

open Finset Submodule

namespace Papers.arxiv_2301_00753

/-! ### Theorem 2.2(2): Puncturing pure quantum stabilizer codes -/

section PuncturePure

/-- **Theorem 2.2(2)**: If `n, d ≥ 2` and a pure `[[n, k, d]]_p` quantum
stabilizer code exists, then a pure `[[n - 1, k + 1, d - 1]]_p` quantum stabilizer code exists. -/
theorem QuantumStabilizerCode.puncturePure {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {n k d : ℕ} [NeZero n] (hn : 2 ≤ n) (hd : 2 ≤ d) (Q : QuantumStabilizerCode p F ω n k d)
    (hpure : Q.IsPure) :
    ∃ (n' k' d' : ℕ) (_ : NeZero n') (Q' : QuantumStabilizerCode p F ω n' k' d'),
      n' = n - 1 ∧ k' = k + 1 ∧ d' = d - 1 ∧ Q'.IsPure := by
  classical
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 1 ≤ m := by omega
  let _ : NeZero m := ⟨by omega⟩
  have hpure_eq := hpure
  rw [QuantumStabilizerCode.IsPure_def] at hpure_eq
  -- Pick a minimum-weight vector `w₀ ∈ Q.stabilizer^{⊥_s}` of weight `d ≥ 2` and a nonzero index
  have hex_w₀ : ∃ w₀ ∈ symplecticDual p F ω (m + 1) Q.stabilizer, w₀ ≠ 0 ∧ hammingNorm w₀ = d := by
    have hne : (symplecticDual p F ω (m + 1) Q.stabilizer : Set (Fin (m + 1) → F)).Nontrivial := by
      by_contra hsub
      rw [Set.not_nontrivial_iff] at hsub
      have htop : extendedMinDist
          (symplecticDual p F ω (m + 1) Q.stabilizer : Set (Fin (m + 1) → F)) = ⊤ := by
        refine eq_top_iff.mpr (le_iInf₂ fun x hx ↦ le_iInf fun hx0 ↦ ?_)
        exact absurd (hsub hx (symplecticDual p F ω (m + 1) Q.stabilizer).zero_mem) hx0
      rw [htop] at hpure_eq
      exact WithTop.coe_ne_top hpure_eq
    obtain ⟨w₀, hw₀d, hw₀0, hw₀n⟩ := Set.exists_hammingNorm_eq_hammingMinDist
      (E := (symplecticDual p F ω (m + 1) Q.stabilizer).toAddSubgroup)
      (fun h ↦ hne.not_subsingleton (by rw [← Submodule.coe_toAddSubgroup, h]; simp))
    rw [← Submodule.coe_toAddSubgroup, extendedMinDist_of_nontrivial hne] at hpure_eq
    exact ⟨w₀, hw₀d, hw₀0, hw₀n.trans (WithTop.coe_inj.mp hpure_eq.symm)⟩
  obtain ⟨w₀, hw₀d, hw₀0, hw₀n⟩ := hex_w₀
  have hex_i₀ : ∃ i₀ : Fin (m + 1), w₀ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw₀0 (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  -- Define insertion at `i₀` (`insertAt`) and deletion at `i₀` (`dropAt`)
  let dropAt : (Fin (m + 1) → F) →ₗ[ZMod p] (Fin m → F) :=
    { toFun := fun w j ↦ w (i₀.succAbove j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let insertAt : (Fin m → F) →ₗ[ZMod p] (Fin (m + 1) → F) :=
    { toFun := fun u ↦ i₀.insertNth 0 u
      map_add' := fun u v ↦ by
        ext i; refine Fin.succAboveCases i₀ ?_ ?_ i <;> simp
      map_smul' := fun c u ↦ by
        ext i; refine Fin.succAboveCases i₀ ?_ ?_ i <;> simp }
  have hdrop_insert : ∀ u : Fin m → F, dropAt (insertAt u) = u := fun u ↦ by
    ext j; simp [dropAt, insertAt]
  have hdecomp : ∀ w : Fin (m + 1) → F,
      w = insertAt (dropAt w) + Pi.single i₀ (w i₀) := by
    intro w
    ext i
    refine Fin.succAboveCases i₀ ?_ ?_ i
    · simp [insertAt]
    · intro j
      simp [dropAt, insertAt]
  have hsymp_split : ∀ u v : Fin (m + 1) → F,
      symplecticForm p F ω (m + 1) u v =
        (coordZero p F ω (v i₀) * coordOne p F ω (u i₀) -
          coordZero p F ω (u i₀) * coordOne p F ω (v i₀)) +
        symplecticForm p F ω m (dropAt u) (dropAt v) := by
    intro u v
    simp only [symplecticForm_apply, dropAt, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_succAbove _ i₀]
  let S0 : Submodule (ZMod p) (Fin m → F) := Q.stabilizer.comap insertAt
  have hdualS0 : symplecticDual p F ω m S0 =
      (symplecticDual p F ω (m + 1) Q.stabilizer).map dropAt := by
    apply le_antisymm
    · suffices h : symplecticDual p F ω m
          ((symplecticDual p F ω (m + 1) Q.stabilizer).map dropAt) ≤ S0 by
        calc
          symplecticDual p F ω m S0 ≤
              symplecticDual p F ω m
                (symplecticDual p F ω m ((symplecticDual p F ω (m + 1) Q.stabilizer).map dropAt)) :=
            symplecticDual_antitone p F ω m h
          _ = (symplecticDual p F ω (m + 1) Q.stabilizer).map dropAt :=
            symplecticDual_symplecticDual p F ω m _
      intro u hu
      change insertAt u ∈ Q.stabilizer
      rw [← symplecticDual_symplecticDual p F ω (m + 1) Q.stabilizer]
      intro w hw
      rw [hsymp_split]
      have hi_zero : insertAt u i₀ = 0 := by simp [insertAt]
      have hdrop_u : dropAt (insertAt u) = u := hdrop_insert u
      rw [hi_zero, hdrop_u, hu (dropAt w) (Submodule.mem_map_of_mem hw)]
      simp
    · rintro _ ⟨w, hw, rfl⟩ u hu
      have h := hw (insertAt u) hu
      rw [hsymp_split] at h
      have hi_zero : insertAt u i₀ = 0 := by simp [insertAt]
      have hdrop_u : dropAt (insertAt u) = u := hdrop_insert u
      rw [hi_zero, hdrop_u] at h
      simpa using h
  -- Coordinate `i₀` projection on `Q.stabilizer` is surjective onto `F` because `d ≥ 2`
  let evalAt : (Fin (m + 1) → F) →ₗ[ZMod p] F :=
    { toFun := fun w ↦ w i₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have heval_surj : Q.stabilizer.map evalAt = ⊤ := by
    let ι1 : F →ₗ[ZMod p] (Fin 1 → F) :=
      { toFun := fun a _ ↦ a
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hι1_inj : Function.Injective ι1 := fun a b h ↦ congrFun h 0
    suffices h1 : (Q.stabilizer.map evalAt).map ι1 = ⊤ by
      rw [eq_top_iff]
      intro a _
      have ha : ι1 a ∈ (Q.stabilizer.map evalAt).map ι1 := h1 ▸ Submodule.mem_top
      rcases Submodule.mem_map.mp ha with ⟨b, hb, hba⟩
      rwa [← hι1_inj hba]
    suffices hdual1 : symplecticDual p F ω 1 ((Q.stabilizer.map evalAt).map ι1) = ⊥ by
      rw [← symplecticDual_symplecticDual p F ω 1 ((Q.stabilizer.map evalAt).map ι1), hdual1,
        symplecticDual_bot]
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_bot]
    ext j
    fin_cases j
    by_contra hu0
    have hsingle : (Pi.single i₀ (u 0) : Fin (m + 1) → F) ∈
        symplecticDual p F ω (m + 1) Q.stabilizer := by
      intro w hw
      rw [hsymp_split]
      have hdrop_s : dropAt (Pi.single i₀ (u 0) : Fin (m + 1) → F) = 0 := by
        ext k; simp [dropAt]
      rw [hdrop_s, map_zero, add_zero]
      have h0 := hu (ι1 (w i₀)) (Submodule.mem_map_of_mem ⟨w, hw, rfl⟩)
      simpa [symplecticForm_apply, ι1] using h0
    have hs_ne : (Pi.single i₀ (u 0) : Fin (m + 1) → F) ≠ 0 := by
      intro h
      exact hu0 (by simpa using congrFun h i₀)
    have hwt_s : hammingNorm (Pi.single i₀ (u 0) : Fin (m + 1) → F) = 1 := by
      simp only [hammingNorm, Finset.card_filter, Pi.single_apply]
      rw [Finset.sum_eq_single i₀]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (not_not.mp h) (by simpa using hu0))]
      · intro b _ hbi; simp [hbi]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hle_d : (d : WithTop ℕ) ≤
        (hammingNorm (Pi.single i₀ (u 0) : Fin (m + 1) → F) : WithTop ℕ) := by
      rw [hpure_eq]
      exact iInf₂_le_of_le (Pi.single i₀ (u 0) : Fin (m + 1) → F) hsingle
        (iInf_le_of_le hs_ne le_rfl)
    rw [hwt_s] at hle_d
    have hle_d' : d ≤ 1 := WithTop.coe_le_coe.mp hle_d
    omega
  have hker_eval : LinearMap.ker (evalAt.comp Q.stabilizer.subtype) =
      (⊤ : Submodule (ZMod p) S0).map
        ((insertAt.comp S0.subtype).codRestrict Q.stabilizer fun u ↦ u.2) := by
    ext ⟨w, hw⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, evalAt,
      LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_map, Subtype.ext_iff]
    refine ⟨fun hw0 ↦ ⟨⟨dropAt w, ?_⟩, Submodule.mem_top, ?_⟩, ?_⟩
    · change insertAt (dropAt w) ∈ Q.stabilizer
      have heq : insertAt (dropAt w) = w := by
        have hd := hdecomp w
        rw [hw0, Pi.single_zero, add_zero] at hd
        exact hd.symm
      rwa [heq]
    · have hd := hdecomp w
      rw [hw0, Pi.single_zero, add_zero] at hd
      exact hd.symm
    · rintro ⟨u, _, rfl⟩
      exact Fin.insertNth_apply_same (α := fun _ ↦ F) i₀ 0 u.1
  have hker_eval_dim : Module.finrank (ZMod p) (LinearMap.ker (evalAt.comp Q.stabilizer.subtype)) =
      Module.finrank (ZMod p) S0 := by
    rw [hker_eval]
    let fS0 : S0 →ₗ[ZMod p] Q.stabilizer :=
      LinearMap.codRestrict Q.stabilizer (insertAt.comp S0.subtype) fun u ↦ u.2
    have hinj : Function.Injective fS0 := by
      intro u v huv
      have hdrop := congrArg (dropAt ∘ Subtype.val) huv
      change dropAt (insertAt u.1) = dropAt (insertAt v.1) at hdrop
      rw [hdrop_insert, hdrop_insert] at hdrop
      exact Subtype.ext hdrop
    let eS0 : S0 ≃ₗ[ZMod p] LinearMap.range fS0 := LinearEquiv.ofInjective fS0 hinj
    have htop_dim := (eS0.submoduleMap (⊤ : Submodule (ZMod p) S0)).symm.finrank_eq
    have hmap_top : (⊤ : Submodule (ZMod p) S0).map eS0.toLinearMap = ⊤ :=
      Submodule.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨eS0.symm y, trivial, eS0.apply_symm_apply y⟩⟩
    rw [hmap_top, finrank_top, finrank_top] at htop_dim
    rwa [← LinearMap.range_eq_map]
  have hS0_dim : Module.finrank (ZMod p) S0 = m - (k + 1) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (evalAt.comp Q.stabilizer.subtype)
    have hrange : LinearMap.range (evalAt.comp Q.stabilizer.subtype) = Q.stabilizer.map evalAt := by
      ext a; simp [Submodule.mem_map]
    rw [hrange, heval_surj, finrank_top, hker_eval_dim, Q.finrank_stabilizer] at hrk
    have hF2 : Module.finrank (ZMod p) F = 2 := QuadraticBasis.finrank_eq_two (p := p) (ω := ω)
    have := Q.k_le_n
    omega
  have hk1_le : k + 1 ≤ m := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (evalAt.comp Q.stabilizer.subtype)
    have hrange : LinearMap.range (evalAt.comp Q.stabilizer.subtype) = Q.stabilizer.map evalAt := by
      ext a; simp [Submodule.mem_map]
    rw [hrange, heval_surj, finrank_top, hker_eval_dim, Q.finrank_stabilizer] at hrk
    have hF2 : Module.finrank (ZMod p) F = 2 := QuadraticBasis.finrank_eq_two (p := p) (ω := ω)
    omega
  have hsoS0 : IsSymplecticSelfOrthogonal p F ω m S0 := by
    intro u hu
    rw [hdualS0]
    exact Submodule.mem_map.mpr ⟨insertAt u, Q.selfOrthogonal hu, hdrop_insert u⟩
  have hwt_drop : ∀ w : Fin (m + 1) → F,
      hammingNorm w = (if w i₀ = 0 then 0 else 1) + hammingNorm (dropAt w) := by
    intro w
    simp only [hammingNorm, dropAt, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ i₀]
    by_cases h1 : w i₀ = 0
    · simp [h1]
    · simp [h1]
  have hdistS0 : extendedMinDist (symplecticDual p F ω m S0 : Set (Fin m → F)) =
      ((d - 1 : ℕ) : WithTop ℕ) := by
    rw [hdualS0]
    apply le_antisymm
    · have hdrop_w₀_ne : dropAt w₀ ≠ 0 := by
        intro h0
        have hw := hwt_drop w₀
        rw [h0, hammingNorm_zero, add_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hi₀), hw₀n] at hw
        omega
      have hdrop_w₀_wt : hammingNorm (dropAt w₀) = d - 1 := by
        have hw := hwt_drop w₀
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi₀), hw₀n] at hw
        omega
      refine (iInf₂_le_of_le (α := WithTop ℕ) (dropAt w₀) (Submodule.mem_map_of_mem hw₀d)
        (iInf_le_of_le hdrop_w₀_ne le_rfl)).trans ?_
      rw [hdrop_w₀_wt]
    · refine le_iInf₂ fun y hy ↦ le_iInf fun hy0 ↦ ?_
      rcases Submodule.mem_map.mp hy with ⟨w, hw, rfl⟩
      have hw0 : w ≠ 0 := fun h ↦ hy0 (by rw [h, map_zero])
      have hle_d : (d : WithTop ℕ) ≤ (hammingNorm w : WithTop ℕ) := by
        rw [hpure_eq]
        exact iInf₂_le_of_le w hw (iInf_le_of_le hw0 le_rfl)
      have hle_d' : d ≤ hammingNorm w := Nat.cast_le.mp hle_d
      refine Nat.cast_le.mpr ?_
      have hw := hwt_drop w
      split_ifs at hw <;> omega
  refine ⟨m, k + 1, d - 1, inferInstance,
    QuantumStabilizerCode.ofClassical S0 hsoS0 hS0_dim hk1_le ?_, rfl, rfl, rfl, ?_⟩
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    apply le_antisymm
    · rw [← hdistS0]
      refine le_iInf₂ fun x hx ↦ le_iInf fun hx0 ↦ ?_
      exact iInf₂_le_of_le x hx.1 (iInf_le_of_le hx0 le_rfl)
    · have hdrop_w₀_not : dropAt w₀ ∉ S0 := by
        intro hmem
        have hw₀_eq : w₀ = insertAt (dropAt w₀) + Pi.single i₀ (w₀ i₀) := hdecomp w₀
        have hsingle_d : (Pi.single i₀ (w₀ i₀) : Fin (m + 1) → F) ∈
            symplecticDual p F ω (m + 1) Q.stabilizer := by
          have hsub : w₀ - insertAt (dropAt w₀) ∈ symplecticDual p F ω (m + 1) Q.stabilizer :=
            sub_mem hw₀d (Q.selfOrthogonal hmem)
          have heq : w₀ - insertAt (dropAt w₀) = Pi.single i₀ (w₀ i₀) :=
            sub_eq_of_eq_add' hw₀_eq
          rwa [← heq]
        have hs_ne : (Pi.single i₀ (w₀ i₀) : Fin (m + 1) → F) ≠ 0 :=
          fun h ↦ hi₀ (by simpa using congrFun h i₀)
        have hwt_s : hammingNorm (Pi.single i₀ (w₀ i₀) : Fin (m + 1) → F) = 1 := by
          simp only [hammingNorm, Finset.card_filter, Pi.single_apply]
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro b _ hbi; simp [hbi]
          · intro hi; exact absurd (Finset.mem_univ i₀) hi
        have hle_d : (d : WithTop ℕ) ≤
            (hammingNorm (Pi.single i₀ (w₀ i₀) : Fin (m + 1) → F) : WithTop ℕ) := by
          rw [hpure_eq]
          exact iInf₂_le_of_le (Pi.single i₀ (w₀ i₀) : Fin (m + 1) → F)
            hsingle_d (iInf_le_of_le hs_ne le_rfl)
        rw [hwt_s] at hle_d
        have hle_d' : d ≤ 1 := Nat.cast_le.mp hle_d
        omega
      have hdrop_w₀_ne : dropAt w₀ ≠ 0 := fun h ↦ hdrop_w₀_not (h ▸ S0.zero_mem)
      have hdrop_w₀_wt : hammingNorm (dropAt w₀) = d - 1 := by
        have hw := hwt_drop w₀
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi₀), hw₀n] at hw
        omega
      refine (iInf₂_le_of_le (α := WithTop ℕ) (dropAt w₀)
        ⟨hdualS0 ▸ Submodule.mem_map_of_mem hw₀d, hdrop_w₀_not⟩
        (iInf_le_of_le hdrop_w₀_ne le_rfl)).trans ?_
      rw [hdrop_w₀_wt]
  · rw [QuantumStabilizerCode.IsPure_def, QuantumStabilizerCode.ofClassical_stabilizer]
    exact hdistS0.symm

end PuncturePure

/-! ### Theorem 5.1: Binary quantum stabilizer codes from nearly self-orthogonal codes -/

section NearlySelfOrthogonalConstruction

private theorem orthogonal_sub_symplectic_pair {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (B : LinearMap.BilinForm (ZMod 2) W) (halt : B.IsAlt) {u v : W}
    (huv : B u v = 1) (hvu : B v u = 1) (x : W) :
    x - (B x v • u + B u x • v) ∈ (Submodule.span (ZMod 2) {u, v}).orthogonalBilin B := by
  intro y hy
  rcases Submodule.mem_span_pair.mp hy with ⟨a, b, rfl⟩
  have h2 : ∀ z₁ z₂ : ZMod 2, z₁ + z₂ = 0 → z₁ = z₂ := by decide
  have hxu : B u x = B x u := by
    have h0 := halt (u + x)
    simp only [map_add, LinearMap.add_apply, halt u, halt x, zero_add, add_zero] at h0
    exact h2 _ _ ((add_comm (B u x) (B x u)).trans h0)
  have hxv : B v x = B x v := by
    have h0 := halt (v + x)
    simp only [map_add, LinearMap.add_apply, halt v, halt x, zero_add, add_zero] at h0
    exact h2 _ _ ((add_comm (B v x) (B x v)).trans h0)
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    map_sub, map_add, map_smul, map_smul, map_sub, map_add, map_smul, map_smul,
    halt u, halt v, huv, hvu, hxu, hxv]
  simp only [smul_eq_mul]
  ring

/-- Inductive symplectic basis existence over `ZMod 2`: any finite-dimensional `ZMod 2`-subspace
`W` equipped with an alternating nondegenerate bilinear form `B` has even dimension `2 * r` and
admits a surjective `ZMod 2`-linear symplectic isometry `ψ : W →ₗ[ZMod 2] (Fin r → F)`. -/
private theorem exists_symplectic_isometry_zmod_two {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (B : LinearMap.BilinForm (ZMod 2) V)
    (halt : B.IsAlt) (hnd : B.Nondegenerate) :
    ∃ (r : ℕ) (ψ : V →ₗ[ZMod 2] (Fin r → F)),
      Module.finrank (ZMod 2) V = 2 * r ∧
      Function.Surjective ψ ∧
      ∀ x y : V, symplecticForm 2 F ω r (ψ x) (ψ y) = B x y := by
  suffices h : ∀ (d : ℕ) (W : Submodule (ZMod 2) V),
      Module.finrank (ZMod 2) W = d →
      (B.restrict W).IsAlt → (B.restrict W).Nondegenerate →
      ∃ (r : ℕ) (ψ : W →ₗ[ZMod 2] (Fin r → F)),
        d = 2 * r ∧
        Function.Surjective ψ ∧
        ∀ x y : W, symplecticForm 2 F ω r (ψ x) (ψ y) = B x.1 y.1 by
    obtain ⟨r, ψ, hd, hsurj, hiso⟩ := h (Module.finrank (ZMod 2) V) ⊤
      (finrank_top (ZMod 2) V) (fun x ↦ halt x.1)
      ⟨fun x hx ↦ Subtype.ext (hnd.1 x.1 fun y ↦ hx ⟨y, trivial⟩),
       fun y hy ↦ Subtype.ext (hnd.2 y.1 fun x ↦ hy ⟨x, trivial⟩)⟩
    exact ⟨r, ψ.comp (LinearEquiv.ofTop ⊤ rfl).symm.toLinearMap, hd,
      hsurj.comp (LinearEquiv.ofTop ⊤ rfl).symm.surjective,
      fun x y ↦ hiso ⟨x, trivial⟩ ⟨y, trivial⟩⟩
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro W hdW haltW hndW
    by_cases hd0 : d = 0
    · refine ⟨0, 0, hd0, fun y ↦ ⟨0, funext fun i ↦ Fin.elim0 i⟩, fun x y ↦ ?_⟩
      have hsub : Subsingleton W := (finrank_eq_zero.mp (hdW.trans hd0)) ▸ inferInstance
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
      simp [symplecticForm_apply]
    · have hpos : 0 < Module.finrank (ZMod 2) W := by omega
      have hex_u : ∃ u : W, u ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsub : Subsingleton W := ⟨fun a b ↦ by rw [hall a, hall b]⟩
        have h0 : Module.finrank (ZMod 2) W = 0 := Module.finrank_zero_of_subsingleton
        omega
      obtain ⟨u, hu0⟩ := hex_u
      have hex_v : ∃ v : W, B.restrict W u v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu0 (hndW.1 u hall)
      obtain ⟨v, huv_ne⟩ := hex_v
      have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have huv : B u.1 v.1 = 1 := by
        rcases hcases (B.restrict W u v) with h | h
        · exact absurd h huv_ne
        · exact h
      have hvu : B v.1 u.1 = 1 := by
        have h0 := halt (u.1 + v.1)
        simp only [map_add, LinearMap.add_apply, halt u.1, halt v.1, zero_add, add_zero, huv] at h0
        rcases hcases (B v.1 u.1) with h | h
        · rw [h, zero_add] at h0; exact absurd h0 one_ne_zero
        · exact h
      let H : Submodule (ZMod 2) W := Submodule.span (ZMod 2) {u, v}
      let Hperp : Submodule (ZMod 2) W := H.orthogonalBilin (B.restrict W)
      have hH_indep : ∀ a b : ZMod 2, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
        intro a b hab
        have h1 := congrArg (fun z ↦ B.restrict W z v) hab
        have h2 := congrArg (fun z ↦ B.restrict W u z) hab
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_zero,
          haltW u, haltW v, smul_eq_mul, mul_zero, zero_add, add_zero] at h1 h2
        have h1' : a * B u.1 v.1 = 0 := h1
        have h2' : b * B u.1 v.1 = 0 := h2
        rw [huv, mul_one] at h1' h2'
        exact ⟨h1', h2'⟩
      have hdisj : H ⊓ Hperp = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        rcases Submodule.mem_span_pair.mp hx.1 with ⟨a, b, rfl⟩
        have h1 : B.restrict W u (a • u + b • v) = 0 :=
          hx.2 u (Submodule.subset_span (by simp))
        have h2 : B.restrict W v (a • u + b • v) = 0 :=
          hx.2 v (Submodule.subset_span (by simp))
        simp only [map_add, map_smul, haltW u, haltW v,
          smul_eq_mul, mul_zero, zero_add, add_zero] at h1 h2
        have h1' : b * B u.1 v.1 = 0 := h1
        have h2' : a * B v.1 u.1 = 0 := h2
        rw [huv, mul_one] at h1'
        rw [hvu, mul_one] at h2'
        rw [h1', h2', zero_smul, zero_smul, add_zero]
      have hH_dim : Module.finrank (ZMod 2) H = 2 := by
        let φH : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] H :=
          { toFun := fun ab ↦ ⟨ab.1 • u + ab.2 • v,
              Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
            map_add' := fun x y ↦ Subtype.ext (by simp [add_smul]; abel)
            map_smul' := fun c x ↦ Subtype.ext (by simp [smul_add, smul_smul]) }
        have hbij : Function.Bijective φH := by
          refine ⟨fun x y hxy ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
          · have hsub : (x.1 - y.1) • u + (x.2 - y.2) • v = 0 := by
              have hval := congrArg Subtype.val hxy
              simp only [φH, LinearMap.coe_mk, AddHom.coe_mk] at hval
              rw [sub_smul, sub_smul]
              calc
                x.1 • u - y.1 • u + (x.2 • v - y.2 • v) =
                    (x.1 • u + x.2 • v) - (y.1 • u + y.2 • v) := by abel
                _ = 0 := sub_eq_zero.mpr hval
            obtain ⟨h1, h2⟩ := hH_indep _ _ hsub
            exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
          · rcases Submodule.mem_span_pair.mp hz with ⟨a, b, rfl⟩
            exact ⟨(a, b), rfl⟩
        rw [← (LinearEquiv.ofBijective φH hbij).finrank_eq, Module.finrank_prod,
          Module.finrank_self (R := ZMod 2)]
      have hHperp_dim : Module.finrank (ZMod 2) Hperp + 2 = d := by
        let projH : W →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
          { toFun := fun x ↦ (B.restrict W u x, B.restrict W v x)
            map_add' := fun x y ↦ Prod.ext (map_add _ _ _) (map_add _ _ _)
            map_smul' := fun c x ↦ Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
        have hker : LinearMap.ker projH = Hperp := by
          ext x
          simp only [LinearMap.mem_ker, projH, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero,
            Hperp, Submodule.mem_orthogonalBilin, H]
          refine ⟨fun ⟨hu', hv'⟩ y hy ↦ ?_, fun h ↦
            ⟨h u (Submodule.subset_span (by simp)), h v (Submodule.subset_span (by simp))⟩⟩
          rcases Submodule.mem_span_pair.mp hy with ⟨a, b, rfl⟩
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            hu', hv', mul_zero, add_zero]
        have hsurj_proj : Function.Surjective projH := by
          intro ⟨a, b⟩
          refine ⟨b • u + a • v, Prod.ext ?_ ?_⟩
          · simp only [projH, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul]
            have h1 : b * B.restrict W u u + a * B.restrict W u v = a := by
              have huu : B.restrict W u u = 0 := haltW u
              have huv' : B.restrict W u v = 1 := huv
              rw [huu, huv', mul_zero, mul_one, zero_add]
            exact h1
          · simp only [projH, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul]
            have h2 : b * B.restrict W v u + a * B.restrict W v v = b := by
              have hvv : B.restrict W v v = 0 := haltW v
              have hvu' : B.restrict W v u = 1 := hvu
              rw [hvv, hvu', mul_zero, mul_one, add_zero]
            exact h2
        have hrk := LinearMap.finrank_range_add_finrank_ker projH
        rw [LinearMap.range_eq_top.mpr hsurj_proj, finrank_top, hker, hdW,
          Module.finrank_prod, Module.finrank_self (R := ZMod 2)] at hrk
        omega
      have hcompl : IsCompl H Hperp := by
        rw [isCompl_iff]
        refine ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr ?_⟩
        apply Submodule.eq_top_of_finrank_eq
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq H Hperp
        rw [hdisj, finrank_bot, add_zero, hH_dim] at hsup
        omega
      let W' : Submodule (ZMod 2) V := Hperp.map W.subtype
      let hW'_iso : Hperp ≃ₗ[ZMod 2] W' :=
        Submodule.equivMapOfInjective W.subtype W.injective_subtype Hperp
      have hW'_dim : Module.finrank (ZMod 2) W' = d - 2 := by
        rw [← hW'_iso.finrank_eq]
        omega
      have hndW' : (B.restrict W').Nondegenerate := by
        have hrefl : B.IsRefl := halt.isRefl
        refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
        · rcases Submodule.mem_map.mp x.2 with ⟨x₀, hx₀, hx_eq⟩
          have hx₀_Hperp : x₀ ∈ Hperp := hx₀
          have hx₀_in_H : x₀ ∈ H := by
            have horthW : ∀ z : W, B.restrict W x₀ z = 0 := by
              intro z
              have hz_mem : z ∈ H ⊔ Hperp := by rw [codisjoint_iff.mp hcompl.2]; trivial
              rcases Submodule.mem_sup.mp hz_mem with ⟨h1, hh1, h2, hh2, rfl⟩
              have hb1 : B.restrict W x₀ h1 = 0 := hrefl.eq_iff.mp (hx₀_Hperp h1 hh1)
              have hb2 : B.restrict W x₀ h2 = 0 := by
                have h := hx ⟨W.subtype h2, Submodule.mem_map_of_mem hh2⟩
                change B x.1 h2.1 = 0 at h
                rwa [← hx_eq] at h
              rw [map_add, hb1, hb2, add_zero]
            have hx0 : x₀ = 0 := hndW.1 x₀ horthW
            rw [hx0]; exact H.zero_mem
          have hx0 : x₀ = 0 := by
            have : x₀ ∈ (⊥ : Submodule (ZMod 2) W) := hdisj ▸ ⟨hx₀_in_H, hx₀_Hperp⟩
            exact (Submodule.mem_bot (R := ZMod 2)).mp this
          ext; rw [← hx_eq, hx0]; rfl
        · rcases Submodule.mem_map.mp y.2 with ⟨y₀, hy₀, hy_eq⟩
          have hy₀_in_H : y₀ ∈ H := by
            have horthW : ∀ z : W, B.restrict W z y₀ = 0 := by
              intro z
              have hz_mem : z ∈ H ⊔ Hperp := by rw [codisjoint_iff.mp hcompl.2]; trivial
              rcases Submodule.mem_sup.mp hz_mem with ⟨h1, hh1, h2, hh2, rfl⟩
              have hb1 : B.restrict W h1 y₀ = 0 := hy₀ h1 hh1
              have hb2 : B.restrict W h2 y₀ = 0 := by
                have h := hy ⟨W.subtype h2, Submodule.mem_map_of_mem hh2⟩
                change B h2.1 y.1 = 0 at h
                rwa [← hy_eq] at h
              rw [map_add, LinearMap.add_apply, hb1, hb2, add_zero]
            have hy0 : y₀ = 0 := hndW.2 y₀ horthW
            rw [hy0]; exact H.zero_mem
          have hy0 : y₀ = 0 := by
            have : y₀ ∈ (⊥ : Submodule (ZMod 2) W) := hdisj ▸ ⟨hy₀_in_H, hy₀⟩
            exact (Submodule.mem_bot (R := ZMod 2)).mp this
          ext; rw [← hy_eq, hy0]; rfl
      obtain ⟨r', ψ', hr', hsurj', hiso'⟩ := ih (d - 2) (by omega) W' hW'_dim
        (fun x ↦ halt x.1) hndW'
      let proj1 : W →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x ↦ B.restrict W x v
          map_add' := fun _ _ ↦ by simp [map_add]
          map_smul' := fun _ _ ↦ by simp [map_smul] }
      let proj2 : W →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x ↦ B.restrict W u x
          map_add' := fun _ _ ↦ by simp [map_add]
          map_smul' := fun _ _ ↦ by simp [map_smul] }
      let projHperp : W →ₗ[ZMod 2] Hperp :=
        { toFun := fun x ↦ ⟨x - (proj1 x • u + proj2 x • v),
            orthogonal_sub_symplectic_pair (B.restrict W) haltW huv hvu x⟩
          map_add' := fun x y ↦ Subtype.ext (by simp [add_smul]; abel)
          map_smul' := fun c x ↦ Subtype.ext (by
            dsimp [proj1, proj2]
            rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
              smul_sub, smul_add, mul_smul, mul_smul]) }
      let ψ : W →ₗ[ZMod 2] (Fin (r' + 1) → F) :=
        { toFun := fun x ↦
            Fin.cons (algebraMap (ZMod 2) F (proj1 x) + algebraMap (ZMod 2) F (proj2 x) * ω)
              (ψ' (hW'_iso (projHperp x)))
          map_add' := fun x y ↦ by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp only [map_add, Fin.cons_zero, Pi.add_apply]
              ring
            · intro j
              simp
          map_smul' := fun c x ↦ by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp only [map_smul, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, Algebra.smul_def,
                map_mul, RingHom.id_apply]
              ring
            · intro j
              simp }
      refine ⟨r' + 1, ψ, by omega, ?_, ?_⟩
      · intro w
        obtain ⟨z', hz'⟩ := hsurj' (Fin.tail w)
        let a := coordZero 2 F ω (w 0)
        let b := coordOne 2 F ω (w 0)
        let x : W := a • u + b • v + Hperp.subtype (hW'_iso.symm z')
        have hx_p1 : proj1 x = a := by
          have hz_perp : (hW'_iso.symm z').1 ∈ Hperp := (hW'_iso.symm z').2
          have hzv : B.restrict W (hW'_iso.symm z').1 v = 0 :=
            halt.isRefl.eq_iff.mp (hz_perp v (Submodule.subset_span (by simp)))
          have h1 : B.restrict W u v = 1 := huv
          have h2 : B.restrict W v v = 0 := haltW v
          change B.restrict W (a • u + b • v + Hperp.subtype (hW'_iso.symm z')) v = a
          rw [Submodule.coe_subtype, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
            map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
            h1, h2, hzv]
          simp [smul_eq_mul]
        have hx_p2 : proj2 x = b := by
          have hz_perp : (hW'_iso.symm z').1 ∈ Hperp := (hW'_iso.symm z').2
          have hzu : B.restrict W u (hW'_iso.symm z').1 = 0 :=
            hz_perp u (Submodule.subset_span (by simp))
          have h1 : B.restrict W u u = 0 := haltW u
          have h2 : B.restrict W u v = 1 := huv
          change B.restrict W u (a • u + b • v + Hperp.subtype (hW'_iso.symm z')) = b
          rw [Submodule.coe_subtype, map_add, map_add, map_smul, map_smul, h1, h2, hzu]
          simp [smul_eq_mul]
        have hx_perp : projHperp x = hW'_iso.symm z' := by
          apply Subtype.ext
          change x - (proj1 x • u + proj2 x • v) = (hW'_iso.symm z').1
          rw [hx_p1, hx_p2]
          dsimp only [x]
          abel
        refine ⟨x, ?_⟩
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, hx_p1, hx_p2, a, b]
          exact (eq_coordZero_add_coordOne_mul (p := 2) (ω := ω) (w 0)).symm
        · intro j
          simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ, hx_perp,
            LinearEquiv.apply_symm_apply]
          exact congrFun hz' j
      · intro x y
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, symplecticForm_apply, Fin.sum_univ_succ,
          Fin.cons_zero, Fin.cons_succ, map_add, coordZero_algebraMap (p := 2) (F := F) (ω := ω),
          coordOne_algebraMap (p := 2) (F := F) (ω := ω),
          coordZero_algebraMap_mul_omega (p := 2) (F := F) (ω := ω),
          coordOne_algebraMap_mul_omega (p := 2) (F := F) (ω := ω)]
        have hiso_xy :
            ∑ j : Fin r',
              (coordZero 2 F ω (ψ' (hW'_iso (projHperp y)) j) *
                coordOne 2 F ω (ψ' (hW'_iso (projHperp x)) j) -
               coordZero 2 F ω (ψ' (hW'_iso (projHperp x)) j) *
                coordOne 2 F ω (ψ' (hW'_iso (projHperp y)) j)) =
              B (projHperp x).1.1 (projHperp y).1.1 := by
          have h0 := hiso' (hW'_iso (projHperp x)) (hW'_iso (projHperp y))
          simp only [symplecticForm_apply] at h0
          rw [h0]
          rfl
        rw [hiso_xy]
        have hx_eq : x = (proj1 x • u + proj2 x • v) + (projHperp x).1 := by
          dsimp only [projHperp, LinearMap.coe_mk, AddHom.coe_mk]
          abel
        have hy_eq : y = (proj1 y • u + proj2 y • v) + (projHperp y).1 := by
          dsimp only [projHperp, LinearMap.coe_mk, AddHom.coe_mk]
          abel
        have hyperp_u : B u.1 (projHperp y).1.1 = 0 :=
          (projHperp y).2 u (Submodule.subset_span (by simp))
        have hyperp_v : B v.1 (projHperp y).1.1 = 0 :=
          (projHperp y).2 v (Submodule.subset_span (by simp))
        have hxperp_u' : B (projHperp x).1.1 u.1 = 0 :=
          halt.isRefl.eq_iff.mp ((projHperp x).2 u (Submodule.subset_span (by simp)))
        have hxperp_v' : B (projHperp x).1.1 v.1 = 0 :=
          halt.isRefl.eq_iff.mp ((projHperp x).2 v (Submodule.subset_span (by simp)))
        have hBxy : B x.1 y.1 =
            proj1 y * proj2 x - proj1 x * proj2 y + B (projHperp x).1.1 (projHperp y).1.1 := by
          conv_lhs => rw [hx_eq, hy_eq]
          simp only [Submodule.coe_add, Submodule.coe_smul, map_add, LinearMap.add_apply,
            map_smul, LinearMap.smul_apply, halt u.1, halt v.1, huv, hvu,
            hyperp_u, hyperp_v, hxperp_u', hxperp_v', smul_eq_mul, mul_zero, mul_one,
            zero_add, add_zero]
          have hchar2 : ∀ a b : ZMod 2, a - b = a + b := fun a b ↦ by
            fin_cases a <;> fin_cases b <;> rfl
          rw [hchar2]
          ring
        rw [hBxy]
        ring

/-- **Theorem 5.1 (Dastbasteh & Lisoněk 2023, Corollary 3.3.7)**:
Let `C` be an `(n, 2^k)` additive code over `𝔽_4` (`Module.finrank (ZMod 2) C = k`) and
`r = (2 * n - k - Module.finrank (ZMod 2) (C ⊓ C^{⊥_s})) / 2`. Then there exists a binary
quantum stabilizer code `[[n + r, k + r - n, d]]_2` with
`min {d(C), d(C + C^{⊥_s}) + 1} ≤ d`. -/
theorem quantumStabilizerCodeOfNearlySelfOrthogonal {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n k : ℕ} [NeZero n] (C : Submodule (ZMod 2) (Fin n → F))
    (hdimC : Module.finrank (ZMod 2) C = k) :
    ∃ (r d : ℕ) (_ : QuantumStabilizerCode 2 F ω (n + r) (k + r - n) d),
      2 * r = 2 * n - k - Module.finrank (ZMod 2) ↥(C ⊓ symplecticDual 2 F ω n C) ∧
      extendedMinDist (C : Set (Fin n → F)) ⊓
        (extendedMinDist (((C ⊔ symplecticDual 2 F ω n C : Submodule (ZMod 2) (Fin n → F)) :
          Set (Fin n → F))) + 1) ≤ (d : WithTop ℕ) := by
  classical
  let _ : FiniteDimensional (ZMod 2) F := finiteDimensional_of_quadraticBasis 2 F ω
  let D : Submodule (ZMod 2) (Fin n → F) := symplecticDual 2 F ω n C
  let H : Submodule (ZMod 2) D := (D ⊓ symplecticDual 2 F ω n D).comap D.subtype
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl H
  let B_D : LinearMap.BilinForm (ZMod 2) D := (symplecticForm 2 F ω n).restrict D
  let B : LinearMap.BilinForm (ZMod 2) W := B_D.restrict W
  have haltB : B.IsAlt := fun x ↦ isAlt_symplecticForm 2 F ω n x.1.1
  have hndB : B.Nondegenerate := by
    have hrefl := isRefl_symplecticForm 2 F ω n
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hx_H : x.1 ∈ H := by
        change x.1.1 ∈ D ⊓ symplecticDual 2 F ω n D
        refine ⟨x.1.2, ?_⟩
        change x.1.1 ∈ symplecticDual 2 F ω n D
        rw [mem_symplecticDual]
        intro z hz
        have hzD : (⟨z, hz⟩ : D) ∈ H ⊔ W := by rw [codisjoint_iff.mp hcompl.2]; trivial
        rcases Submodule.mem_sup.mp hzD with ⟨h1, hh1, w1, hw1, hzw⟩
        have hz_eq : z = h1.1 + w1.1 := congrArg Subtype.val hzw.symm
        have hmap : symplecticForm 2 F ω n z x.1.1 =
            symplecticForm 2 F ω n h1.1 x.1.1 + symplecticForm 2 F ω n w1.1 x.1.1 := by
          rw [hz_eq, map_add, LinearMap.add_apply]
        have hh1_0 : symplecticForm 2 F ω n h1.1 x.1.1 = 0 :=
          hrefl.eq_iff.mp (hh1.2 x.1.1 x.1.2)
        have hw1_0 : symplecticForm 2 F ω n w1.1 x.1.1 = 0 :=
          hrefl.eq_iff.mp (hx ⟨w1, hw1⟩)
        rw [hmap, hh1_0, hw1_0, add_zero]
      have hx_bot : x.1 ∈ (⊥ : Submodule (ZMod 2) D) := disjoint_iff.mp hcompl.1 ▸ ⟨hx_H, x.2⟩
      exact Subtype.ext ((Submodule.mem_bot (R := ZMod 2)).mp hx_bot)
    · have hy_H : y.1 ∈ H := by
        change y.1.1 ∈ D ⊓ symplecticDual 2 F ω n D
        refine ⟨y.1.2, ?_⟩
        change y.1.1 ∈ symplecticDual 2 F ω n D
        rw [mem_symplecticDual]
        intro z hz
        have hzD : (⟨z, hz⟩ : D) ∈ H ⊔ W := by rw [codisjoint_iff.mp hcompl.2]; trivial
        rcases Submodule.mem_sup.mp hzD with ⟨h1, hh1, w1, hw1, hzw⟩
        have hz_eq : z = h1.1 + w1.1 := congrArg Subtype.val hzw.symm
        have hmap : symplecticForm 2 F ω n z y.1.1 =
            symplecticForm 2 F ω n h1.1 y.1.1 + symplecticForm 2 F ω n w1.1 y.1.1 := by
          rw [hz_eq, map_add, LinearMap.add_apply]
        have hh1_0 : symplecticForm 2 F ω n h1.1 y.1.1 = 0 :=
          hrefl.eq_iff.mp (hh1.2 y.1.1 y.1.2)
        have hw1_0 : symplecticForm 2 F ω n w1.1 y.1.1 = 0 := hy ⟨w1, hw1⟩
        rw [hmap, hh1_0, hw1_0, add_zero]
      have hy_bot : y.1 ∈ (⊥ : Submodule (ZMod 2) D) := disjoint_iff.mp hcompl.1 ▸ ⟨hy_H, y.2⟩
      exact Subtype.ext ((Submodule.mem_bot (R := ZMod 2)).mp hy_bot)
  obtain ⟨r, ψW, hdimW, hsurjW, hisoW⟩ := exists_symplectic_isometry_zmod_two (ω := ω) B haltB hndB
  -- Extend `ψW` by `0` on `H` to `φ : D →ₗ[ZMod 2] (Fin r → F)`
  let projW : D →ₗ[ZMod 2] W := W.projectionOnto H hcompl.symm
  let φ : D →ₗ[ZMod 2] (Fin r → F) := ψW.comp projW
  have hφ_ker_H : ∀ x : D, x ∈ H → φ x = 0 := by
    intro x hx
    have hp : projW (⟨x, hx⟩ : H) = 0 :=
      Submodule.projectionOnto_apply_right hcompl.symm (⟨x, hx⟩ : H)
    simp only [φ, LinearMap.comp_apply, hp, map_zero]
  have hφ_surj : Function.Surjective φ :=
    hsurjW.comp (Submodule.projectionOnto_surjective hcompl.symm)
  have hφ_iso : ∀ x y : D, symplecticForm 2 F ω r (φ x) (φ y) = symplecticForm 2 F ω n x.1 y.1 := by
    intro x y
    have hx_split : x = (⟨x.1 - (projW x).1.1, sub_mem x.2 (projW x).1.2⟩ : D) + (projW x).1 := by
      ext; simp
    have hy_split : y = (⟨y.1 - (projW y).1.1, sub_mem y.2 (projW y).1.2⟩ : D) + (projW y).1 := by
      ext; simp
    have hproj_sub : ∀ z : D, (⟨z.1 - (projW z).1.1, sub_mem z.2 (projW z).1.2⟩ : D) ∈ H := by
      intro z
      have hzD : z ∈ H ⊔ W := by rw [codisjoint_iff.mp hcompl.2]; trivial
      rcases Submodule.mem_sup.mp hzD with ⟨h1, hh1, w1, hw1, rfl⟩
      have hpw : projW (h1 + w1) = ⟨w1, hw1⟩ := by
        have hp1 : projW (⟨h1, hh1⟩ : H) = 0 :=
          Submodule.projectionOnto_apply_right hcompl.symm (⟨h1, hh1⟩ : H)
        have hp2 : projW (⟨w1, hw1⟩ : W) = ⟨w1, hw1⟩ :=
          Submodule.projectionOnto_apply_left hcompl.symm (⟨w1, hw1⟩ : W)
        change projW (h1 + w1) = ⟨w1, hw1⟩
        rw [map_add, hp1, hp2, zero_add]
      have hsub_eq : (⟨(h1 + w1).1 - (projW (h1 + w1)).1.1,
          sub_mem (h1 + w1).2 (projW (h1 + w1)).1.2⟩ : D) = h1 := by
        ext
        simp [hpw]
      rwa [hsub_eq]
    have hxH := hproj_sub x
    have hyH := hproj_sub y
    change symplecticForm 2 F ω r (ψW (projW x)) (ψW (projW y)) = _
    rw [hisoW]
    change symplecticForm 2 F ω n (projW x).1.1 (projW y).1.1 = symplecticForm 2 F ω n x.1 y.1
    have href := isRefl_symplecticForm 2 F ω n
    have h1 : symplecticForm 2 F ω n (x.1 - (projW x).1.1) (projW y).1.1 = 0 :=
      href.eq_iff.mp (hxH.2 (projW y).1.1 (projW y).1.2)
    have h2 : symplecticForm 2 F ω n (projW x).1.1 (y.1 - (projW y).1.1) = 0 :=
      hyH.2 (projW x).1.1 (projW x).1.2
    have h3 : symplecticForm 2 F ω n (x.1 - (projW x).1.1) (y.1 - (projW y).1.1) = 0 :=
      href.eq_iff.mp (hxH.2 (y.1 - (projW y).1.1) (sub_mem y.2 (projW y).1.2))
    conv_rhs => rw [hx_split, hy_split]
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply, h1, h2, h3, zero_add]
  -- Define graph stabilizer code `S̃ = {Fin.append x.1 (φ x) | x : D}` in `Fin (n + r) → F`
  let graphMap : D →ₗ[ZMod 2] (Fin (n + r) → F) :=
    { toFun := fun x ↦ Fin.append x.1 (φ x)
      map_add' := fun x y ↦ by
        ext i; refine Fin.addCases ?_ ?_ i <;> simp
      map_smul' := fun c x ↦ by
        ext i; refine Fin.addCases ?_ ?_ i <;> simp }
  have hgraph_inj : Function.Injective graphMap := by
    intro x y hxy
    apply Subtype.ext
    ext i
    simpa [graphMap] using congrFun hxy (Fin.castAdd r i)
  let S : Submodule (ZMod 2) (Fin (n + r) → F) := LinearMap.range graphMap
  have hdimD : Module.finrank (ZMod 2) D = 2 * n - k := by
    have hd := finrank_add_finrank_symplecticDual 2 F ω n C
    dsimp only [D]
    omega
  have h2r : 2 * r = 2 * n - k - Module.finrank (ZMod 2) ↥(C ⊓ D) := by
    have hH_iso : H ≃ₗ[ZMod 2] ↥(D ⊓ symplecticDual 2 F ω n D) :=
      (LinearEquiv.ofInjective (D.subtype.comp H.subtype)
        (D.injective_subtype.comp H.injective_subtype)).trans
        (LinearEquiv.ofEq _ _ (by ext v; simp [H, and_comm]))
    have hH_dim : Module.finrank (ZMod 2) H = Module.finrank (ZMod 2) ↥(C ⊓ D) := by
      rw [hH_iso.finrank_eq]
      have hDD : D ⊓ symplecticDual 2 F ω n D = C ⊓ D := by
        dsimp only [D]
        rw [symplecticDual_symplecticDual, inf_comm]
      rw [hDD]
    have hcompl_dim := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hH_dim, hdimW, hdimD] at hcompl_dim
    omega
  have hk_le_nr : k + r - n ≤ n + r := by
    have hleC : k ≤ 2 * n := by
      have hd := finrank_add_finrank_symplecticDual 2 F ω n C
      omega
    omega
  have hdimS : Module.finrank (ZMod 2) S = (n + r) - (k + r - n) := by
    have hr : Module.finrank (ZMod 2) S = Module.finrank (ZMod 2) D :=
      (LinearEquiv.ofInjective graphMap hgraph_inj).finrank_eq.symm
    rw [hr, hdimD]
    have hleC : k ≤ 2 * n := by
      have hd := finrank_add_finrank_symplecticDual 2 F ω n C
      omega
    have hleCD_D : Module.finrank (ZMod 2) ↥(C ⊓ D) ≤ 2 * n - k :=
      (Submodule.finrank_mono inf_le_right).trans hdimD.le
    have hleCD_C : Module.finrank (ZMod 2) ↥(C ⊓ D) ≤ k :=
      (Submodule.finrank_mono inf_le_left).trans hdimC.le
    have h2r' : 2 * r = 2 * n - k - Module.finrank (ZMod 2) ↥(C ⊓ D) := h2r
    omega
  have hsymp_append : ∀ (u₁ u₂ : Fin n → F) (v₁ v₂ : Fin r → F),
      symplecticForm 2 F ω (n + r) (Fin.append u₁ v₁) (Fin.append u₂ v₂) =
        symplecticForm 2 F ω n u₁ u₂ + symplecticForm 2 F ω r v₁ v₂ := by
    intro u₁ u₂ v₁ v₂
    simp only [symplecticForm_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hsoS : IsSymplecticSelfOrthogonal 2 F ω (n + r) S := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change symplecticForm 2 F ω (n + r) (Fin.append y.1 (φ y)) (Fin.append x.1 (φ x)) = 0
    rw [hsymp_append, hφ_iso y x]
    have h2 : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by fin_cases a <;> rfl
    exact h2 _
  let Q := quantumStabilizerCodeOfSelfOrthogonal hk_le_nr S hsoS hdimS
  refine ⟨r, _, Q, h2r, ?_⟩
  have hQ_stab : Q.stabilizer = S :=
    quantumStabilizerCodeOfSelfOrthogonal_stabilizer hk_le_nr S hsoS hdimS
  have hdQ := Q.minDist_eq
  rw [hQ_stab] at hdQ
  have hbound_vec : ∀ w : Fin (n + r) → F, w ∈ symplecticDual 2 F ω (n + r) S → w ∉ S →
      extendedMinDist (C : Set (Fin n → F)) ⊓
        (extendedMinDist (((C ⊔ D : Submodule (ZMod 2) (Fin n → F)) :
          Set (Fin n → F))) + 1) ≤ (hammingNorm w : WithTop ℕ) := by
    intro w hwd hws
    let y : Fin n → F := fun i ↦ w (Fin.castAdd r i)
    let z : Fin r → F := fun j ↦ w (Fin.natAdd n j)
    have hw_eq : w = Fin.append y z := by
      ext i; refine Fin.addCases ?_ ?_ i <;> simp [y, z]
    have hwt_w : hammingNorm w = hammingNorm y + hammingNorm z := by
      rw [hw_eq]
      simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_add, Fin.append_left,
        Fin.append_right]
    have hy_sup : y ∈ C ⊔ D := by
      have heq_sup : C ⊔ D = symplecticDual 2 F ω n (C ⊓ D) := by
        rw [symplecticDual_inf, symplecticDual_symplecticDual, sup_comm]
      rw [heq_sup, mem_symplecticDual]
      intro u hu
      have huH : (⟨u, hu.2⟩ : D) ∈ H := by
        change u ∈ D ⊓ symplecticDual 2 F ω n D
        rw [symplecticDual_symplecticDual]; exact ⟨hu.2, hu.1⟩
      have h0 := hwd (graphMap ⟨u, hu.2⟩) ⟨⟨u, hu.2⟩, rfl⟩
      rw [hw_eq] at h0
      change symplecticForm 2 F ω (n + r) (Fin.append u (φ ⟨u, hu.2⟩)) (Fin.append y z) = 0 at h0
      rw [hsymp_append, hφ_ker_H ⟨u, hu.2⟩ huH, map_zero, LinearMap.zero_apply, add_zero] at h0
      exact h0
    by_cases hz0 : z = 0
    · have hyC : y ∈ C := by
        rw [← symplecticDual_symplecticDual 2 F ω n C, mem_symplecticDual]
        intro u hu
        have h0 := hwd (graphMap ⟨u, hu⟩) ⟨⟨u, hu⟩, rfl⟩
        rw [hw_eq, hz0] at h0
        change symplecticForm 2 F ω (n + r) (Fin.append u (φ ⟨u, hu⟩)) (Fin.append y 0) = 0 at h0
        rw [hsymp_append, map_zero, add_zero] at h0
        exact h0
      have hy0 : y ≠ 0 := by
        intro hy_zero
        apply hws
        refine ⟨0, ?_⟩
        rw [map_zero, hw_eq, hy_zero, hz0]
        ext i; refine Fin.addCases ?_ ?_ i <;> simp
      have hleC : extendedMinDist (C : Set (Fin n → F)) ≤ (hammingNorm y : WithTop ℕ) :=
        iInf₂_le_of_le y hyC (iInf_le_of_le hy0 le_rfl)
      have hle_nat : hammingNorm y ≤ hammingNorm w := by omega
      exact inf_le_of_left_le (hleC.trans (WithTop.coe_le_coe.mpr hle_nat))
    · have hy0 : y ≠ 0 := by
        intro hy_zero
        apply hz0
        apply (nondegenerate_symplecticForm 2 F ω r).2 z
        intro v
        obtain ⟨x, rfl⟩ := hφ_surj v
        have h0 := hwd (graphMap x) ⟨x, rfl⟩
        rw [hw_eq, hy_zero] at h0
        change symplecticForm 2 F ω (n + r) (Fin.append x.1 (φ x)) (Fin.append 0 z) = 0 at h0
        rw [hsymp_append, map_zero, zero_add] at h0
        exact h0
      have hz_pos : 1 ≤ hammingNorm z := Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp hz0)
      have hleSup : extendedMinDist (((C ⊔ D : Submodule (ZMod 2) (Fin n → F)) :
          Set (Fin n → F))) ≤ (hammingNorm y : WithTop ℕ) :=
        iInf₂_le_of_le y hy_sup (iInf_le_of_le hy0 le_rfl)
      have hle_nat : hammingNorm y + 1 ≤ hammingNorm w := by omega
      have hle_sum : extendedMinDist (((C ⊔ D : Submodule (ZMod 2) (Fin n → F)) :
          Set (Fin n → F))) + 1 ≤ (hammingNorm w : WithTop ℕ) := by
        have h1 : extendedMinDist (((C ⊔ D : Submodule (ZMod 2) (Fin n → F)) :
            Set (Fin n → F))) + 1 ≤ (hammingNorm y : WithTop ℕ) + 1 :=
          add_le_add_left hleSup 1
        exact h1.trans (WithTop.coe_le_coe.mpr hle_nat)
      exact inf_le_of_right_le hle_sum
  split_ifs at hdQ ⊢ with hk0
  · rw [hdQ]
    refine le_iInf₂ fun w hw ↦ le_iInf fun hw0 ↦ ?_
    by_cases hws : w ∈ S
    · rcases hws with ⟨x, rfl⟩
      have hx0 : x.1 ≠ 0 := by
        intro hx_zero
        apply hw0
        have hx_eq : x = 0 := Subtype.ext hx_zero
        rw [hx_eq, map_zero]
      have hwt_w : hammingNorm (graphMap x) = hammingNorm x.1 + hammingNorm (φ x) := by
        simp only [graphMap, LinearMap.coe_mk, AddHom.coe_mk, hammingNorm, Finset.card_filter,
          Fin.sum_univ_add, Fin.append_left, Fin.append_right]
      by_cases hxC : x.1 ∈ C
      · have hle_nat : hammingNorm x.1 ≤ hammingNorm (graphMap x) := by omega
        exact inf_le_of_left_le
          ((iInf₂_le_of_le x.1 hxC (iInf_le_of_le hx0 le_rfl)).trans (Nat.cast_le.mpr hle_nat))
      · have hxH : x ∉ H := by
          intro hx_mem
          have hmem_dd : x.1 ∈ D ⊓ symplecticDual 2 F ω n D := hx_mem
          have hx_dd : x.1 ∈ symplecticDual 2 F ω n D := hmem_dd.2
          dsimp only [D] at hx_dd
          rw [symplecticDual_symplecticDual] at hx_dd
          exact hxC hx_dd
        have hφx0 : φ x ≠ 0 := by
          intro hφ0
          apply hxH
          change x.1 ∈ D ⊓ symplecticDual 2 F ω n D
          refine ⟨x.2, ?_⟩
          rw [SetLike.mem_coe, mem_symplecticDual]
          intro z hz
          have h0 := hφ_iso ⟨z, hz⟩ x
          rw [hφ0, map_zero] at h0
          exact h0.symm
        have hφx_pos : 1 ≤ hammingNorm (φ x) :=
          Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp hφx0)
        have hx_sup : x.1 ∈ C ⊔ D := Submodule.mem_sup_right x.2
        have hleSup : extendedMinDist (((C ⊔ D : Submodule (ZMod 2) (Fin n → F)) :
            Set (Fin n → F))) ≤ (hammingNorm x.1 : WithTop ℕ) :=
          iInf₂_le_of_le x.1 hx_sup (iInf_le_of_le hx0 le_rfl)
        have hle_nat : hammingNorm x.1 + 1 ≤ hammingNorm (graphMap x) := by omega
        have hle_sum : extendedMinDist (((C ⊔ D : Submodule (ZMod 2) (Fin n → F)) :
            Set (Fin n → F))) + 1 ≤ (hammingNorm (graphMap x) : WithTop ℕ) :=
          (add_le_add_left hleSup 1).trans (Nat.cast_le.mpr hle_nat)
        exact inf_le_of_right_le hle_sum
    · exact hbound_vec w (hsoS hw) hws
  · rw [hdQ]
    refine le_iInf₂ fun w hw ↦ le_iInf fun _ ↦ ?_
    exact hbound_vec w hw.1 hw.2

end NearlySelfOrthogonalConstruction

end Papers.arxiv_2301_00753
