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

public import Papers.arxiv_2301_00753.SymplecticCodes
public import PaperLib.InformationTheory.ConstacyclicQMDS.AshikhminKnill

import Mathlib.Algebra.CharP.Two

/-!
# Quantum Stabilizer Codes and Constructions from Additive Codes

Formalization of the quantum stabilizer code framework and constructions in Section 2 of
Dastbasteh and Shivji (`arXiv:2301.00753v1`):

1. **`QuantumStabilizerCode p F ω n k d`**: a `p`-ary `[[n, k, d]]_p` quantum stabilizer code
   consisting of both its classical symplectic self-orthogonal stabilizer additive code
   `stabilizer ≤ (Fin n → F)` over `F = 𝔽_{p^2}` (`finrank_stabilizer = n - k` and stabilizer
   minimum distance `d`) and its genuine complex Hilbert-space stabilizer codespace
   `codespace ≤ QuantumInformation.QuditSpace (ZMod p) (Fin n)` (`(ℂ^p)^{⊗ n}`), realized as
   `QuantumInformation.stabilizerCode` of `stabilizer` and proved to satisfy
   `QuantumInformation.IsQuantumCodeQary codespace k d` (complex dimension `p^k`, `d ≥ 1`, and
   Knill–Laflamme error detection of `d - 1` quantum errors), together with
   `QuantumStabilizerCode.IsPure`.
2. **Theorem 2.1 (`quantumStabilizerCodeOfSelfOrthogonal`)**:
   Construction of an `[[n, k, d]]_p` quantum stabilizer code from any symplectic self-orthogonal
   `(n, p^{n - k})` additive code over `𝔽_{p^2}`.
3. **Theorem 2.2(1),(3)**: Secondary propagation constructions on `[[n, k, d]]_p`:
   - `QuantumStabilizerCode.lengthen`: `[[n, k, d]]_p` (`k > 0`) `↦` `[[n + 1, k, d]]_p`;
   - `QuantumStabilizerCode.subcode`: `[[n, k, d]]_p` (`k > 1`) `↦` `[[n, k - 1, d]]_p`.
   (Theorem 2.2(2) `QuantumStabilizerCode.puncturePure` and Theorem 5.1
   `quantumStabilizerCodeOfNearlySelfOrthogonal` are formalized in
   `Papers.arxiv_2301_00753.QuantumConstruction`.)

## Main declarations

* `QuantumStabilizerCode`, `QuantumStabilizerCode.ofClassical`, `QuantumStabilizerCode.IsPure`.
* `quantumStabilizerCodeOfSelfOrthogonal`.
* `QuantumStabilizerCode.lengthen`, `QuantumStabilizerCode.subcode`.

## Source correspondence

* `AdditiveCyclicCodes_Dastbasteh-Shivji.tex` (`arXiv:2301.00753v1`):
  Section 2, Theorem 2.1 and Theorem 2.2(1),(3).

## Formalization Notes

None.
-/

public section

open Finset Submodule
open scoped InnerProductSpace

namespace Papers.arxiv_2301_00753

section QuantumStabilizerDefs

/-- A `p`-ary **quantum stabilizer code** `[[n, k, d]]_p` realized both by its classical
symplectic self-orthogonal additive stabilizer code `stabilizer ≤ (Fin n → F)` over `F = 𝔽_{p^2}`
and by its genuine complex Hilbert-space stabilizer subspace
`codespace = QuantumInformation.stabilizerCode S ≤ QuditSpace (ZMod p) (Fin n)` (`(ℂ^p)^{⊗ n}`)
satisfying `QuantumInformation.IsQuantumCodeQary codespace k d` (complex dimension `p^k`, `d ≥ 1`,
and Knill–Laflamme error detection of `d - 1` quantum errors). -/
structure QuantumStabilizerCode (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (ω : F) [QuadraticBasis p F ω] (n k d : ℕ) [NeZero n] where
  /-- The symplectic self-orthogonal additive stabilizer code `C ≤ (Fin n → F)`. -/
  stabilizer : Submodule (ZMod p) (Fin n → F)
  selfOrthogonal : IsSymplecticSelfOrthogonal p F ω n stabilizer
  finrank_stabilizer : Module.finrank (ZMod p) stabilizer = n - k
  k_le_n : k ≤ n
  minDist_eq :
    (d : WithTop ℕ) =
      if k = 0 then extendedMinDist (stabilizer : Set (Fin n → F))
      else extendedMinDist ((symplecticDual p F ω n stabilizer : Set (Fin n → F)) \
        (stabilizer : Set (Fin n → F)))
  /-- The complex Hilbert-space stabilizer codespace `V ≤ QuditSpace (ZMod p) (Fin n)`. -/
  codespace : Submodule ℂ (QuantumInformation.QuditSpace (ZMod p) (Fin n))
  codespace_eq :
    codespace =
      QuantumInformation.stabilizerCode
        (stabilizer.map (quadraticCoordEquiv p F ω n).toLinearMap)
  isQuantumCodeQary : QuantumInformation.IsQuantumCodeQary codespace k d

/-- Construct a `QuantumStabilizerCode` from a classical symplectic self-orthogonal additive
stabilizer code `C ≤ (Fin n → F)`, automatically building the Hilbert-space stabilizer subspace
`QuantumInformation.stabilizerCode` and discharging `IsQuantumCodeQary`. -/
noncomputable def QuantumStabilizerCode.ofClassical {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] {n k d : ℕ} [NeZero n]
    (stabilizer : Submodule (ZMod p) (Fin n → F))
    (selfOrthogonal : IsSymplecticSelfOrthogonal p F ω n stabilizer)
    (finrank_stabilizer : Module.finrank (ZMod p) stabilizer = n - k)
    (k_le_n : k ≤ n)
    (minDist_eq :
      (d : WithTop ℕ) =
        if k = 0 then extendedMinDist (stabilizer : Set (Fin n → F))
        else extendedMinDist ((symplecticDual p F ω n stabilizer : Set (Fin n → F)) \
          (stabilizer : Set (Fin n → F)))) :
    QuantumStabilizerCode p F ω n k d := by
  classical
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  let _ : Module.Finite (ZMod p) ↥stabilizer := inferInstance
  let e := quadraticCoordEquiv p F ω n
  let S : Submodule (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p)) :=
    stabilizer.map e.toLinearMap
  have hform_eq : ∀ u v : Fin n → F,
      PaperLib.QuantumInformation.symplecticForm (e u) (e v) =
        -symplecticForm p F ω n u v := by
    intro u v
    rw [PaperLib.QuantumInformation.symplecticForm_def, symplecticForm_apply]
    simp only [dotProduct, e, quadraticCoordEquiv_apply_fst, quadraticCoordEquiv_apply_snd,
      ← Finset.sum_neg_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hwt_eq : ∀ u : Fin n → F,
      PaperLib.QuantumInformation.symplecticWeight (e u) = hammingNorm u := by
    intro u
    rw [PaperLib.QuantumInformation.symplecticWeight]
    have hcard : hammingNorm u = (Finset.univ.filter fun i : Fin n ↦ u i ≠ 0).card := rfl
    rw [hcard]
    congr 1
    ext i
    rw [PaperLib.QuantumInformation.mem_symplecticSupp, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, e, quadraticCoordEquiv_apply_fst,
      quadraticCoordEquiv_apply_snd]
    refine ⟨?_, ?_⟩
    · rintro (h0 | h1) hu
      · exact h0 (by rw [hu, map_zero])
      · exact h1 (by rw [hu, map_zero])
    · intro hu
      by_contra hboth
      rw [not_or, not_not, not_not] at hboth
      exact hu (coord_ext p F ω (hboth.1.trans (map_zero _).symm)
        (hboth.2.trans (map_zero _).symm))
  have hS : S ≤ PaperLib.QuantumInformation.symplecticDual S := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    change PaperLib.QuantumInformation.symplecticForm (e v) (e u) = 0
    rw [hform_eq]
    have huv := selfOrthogonal hu v hv
    rw [huv, neg_zero]
  have hd1 : 1 ≤ d := by
    have h1_top : (1 : WithTop ℕ) ≤ (d : WithTop ℕ) := by
      rw [minDist_eq]
      split_ifs <;> rw [le_extendedMinDist_iff] <;>
        exact fun x _ hx0 ↦ WithTop.coe_le_coe.mpr
          (Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp hx0))
    exact Nat.cast_le.mp h1_top
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hK1 : 1 ≤ Fintype.card (ZMod p) ^ k := by
    rw [ZMod.card]
    exact Nat.one_le_pow k p hp_pos
  have hdim_code :
      Module.finrank ℂ (QuantumInformation.stabilizerCode S) = Fintype.card (ZMod p) ^ k := by
    have hcard_dim := QuantumInformation.card_mul_finrank_stabilizerCode hS
    have hcard_S : Nat.card S = p ^ (n - k) := by
      have heS : stabilizer ≃ S := (e.submoduleMap stabilizer).toEquiv
      rw [← Nat.card_congr heS, Module.natCard_eq_pow_finrank (K := ZMod p) (V := stabilizer),
        finrank_stabilizer, Nat.card_eq_fintype_card, ZMod.card]
    rw [hcard_S, Fintype.card_fin, ZMod.card] at hcard_dim
    have hrhs : p ^ n = p ^ (n - k) * p ^ k := by
      rw [← pow_add, Nat.sub_add_cancel k_le_n]
    rw [hrhs] at hcard_dim
    rw [ZMod.card]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos _) hcard_dim
  have hdet :
      QuantumInformation.DetectsQuantumErrors (QuantumInformation.stabilizerCode S) (d - 1) := by
    by_cases hk0 : k = 0
    · have hdim1 : Module.finrank ℂ (QuantumInformation.stabilizerCode S) = 1 := by
        rw [hdim_code, hk0, pow_zero]
      intro _ _ E _
      let b := Module.finBasisOfFinrankEq ℂ (QuantumInformation.stabilizerCode S) hdim1
      let e₀ : QuantumInformation.QuditSpace (ZMod p) (Fin n) := (b 0).1
      have he₀_ne : e₀ ≠ 0 := fun h0 ↦ (b.ne_zero 0) (Subtype.ext h0)
      have hinner_ne : ⟪e₀, e₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr he₀_ne
      refine ⟨⟪e₀, E e₀⟫_ℂ / ⟪e₀, e₀⟫_ℂ, fun ψ hψ φ hφ ↦ ?_⟩
      have hrepr : ∀ χ (hχ : χ ∈ QuantumInformation.stabilizerCode S), ∃ a : ℂ, χ = a • e₀ := by
        intro χ hχ
        refine ⟨b.repr ⟨χ, hχ⟩ 0, ?_⟩
        have hsum := b.sum_repr ⟨χ, hχ⟩
        rw [Fin.sum_univ_one] at hsum
        exact (congrArg Subtype.val hsum).symm
      obtain ⟨a, rfl⟩ := hrepr ψ hψ
      obtain ⟨c', rfl⟩ := hrepr φ hφ
      rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      field_simp [hinner_ne]
    · refine QuantumInformation.detectsQuantumErrors_stabilizerCode hS hd1 ?_
      intro w hw_dual hw_notS
      let u : Fin n → F := e.symm w
      have hu_eq : e u = w := e.apply_symm_apply w
      have hu_dual : u ∈ symplecticDual p F ω n stabilizer := by
        rw [mem_symplecticDual]
        intro y hy
        have h0 := hw_dual (e y) (Submodule.mem_map_of_mem hy)
        rw [← hu_eq, hform_eq] at h0
        exact neg_eq_zero.mp h0
      have hu_notS : u ∉ stabilizer := fun hu ↦ hw_notS (hu_eq ▸ Submodule.mem_map_of_mem hu)
      have hu0 : u ≠ 0 := fun h0 ↦ hu_notS (h0 ▸ stabilizer.zero_mem)
      have hle_d : (d : WithTop ℕ) ≤ (hammingNorm u : WithTop ℕ) := by
        rw [minDist_eq, ite_eq_right hk0, extendedMinDist_def]
        exact iInf₂_le_of_le u ⟨hu_dual, hu_notS⟩ (iInf_le_of_le hu0 le_rfl)
      rw [← hu_eq, hwt_eq]
      exact Nat.cast_le.mp hle_d
  exact
    { stabilizer := stabilizer
      selfOrthogonal := selfOrthogonal
      finrank_stabilizer := finrank_stabilizer
      k_le_n := k_le_n
      minDist_eq := minDist_eq
      codespace := QuantumInformation.stabilizerCode S
      codespace_eq := rfl
      isQuantumCodeQary := ⟨hK1, hd1, hdim_code, hdet⟩ }

@[simp]
theorem QuantumStabilizerCode.ofClassical_stabilizer {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] {n k d : ℕ} [NeZero n]
    (stabilizer : Submodule (ZMod p) (Fin n → F))
    (selfOrthogonal : IsSymplecticSelfOrthogonal p F ω n stabilizer)
    (finrank_stabilizer : Module.finrank (ZMod p) stabilizer = n - k)
    (k_le_n : k ≤ n)
    (minDist_eq :
      (d : WithTop ℕ) =
        if k = 0 then extendedMinDist (stabilizer : Set (Fin n → F))
        else extendedMinDist ((symplecticDual p F ω n stabilizer : Set (Fin n → F)) \
          (stabilizer : Set (Fin n → F)))) :
    (QuantumStabilizerCode.ofClassical stabilizer selfOrthogonal finrank_stabilizer k_le_n
      minDist_eq).stabilizer = stabilizer := by
  rfl

/-- A `[[n, k, d]]_p` quantum stabilizer code is **pure** when `d = d(stabilizer^{⊥_s})`. -/
@[expose] def QuantumStabilizerCode.IsPure {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] {n k d : ℕ} [NeZero n]
    (Q : QuantumStabilizerCode p F ω n k d) : Prop :=
  (d : WithTop ℕ) = extendedMinDist (symplecticDual p F ω n Q.stabilizer : Set (Fin n → F))

theorem QuantumStabilizerCode.IsPure_def {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] {n k d : ℕ} [NeZero n]
    (Q : QuantumStabilizerCode p F ω n k d) :
    Q.IsPure ↔
      (d : WithTop ℕ) =
        extendedMinDist (symplecticDual p F ω n Q.stabilizer : Set (Fin n → F)) := by rfl

/-- **Theorem 2.1 (Ketkar et al. 2006, Corollary 16)**:
Every symplectic self-orthogonal `(n, p^{n - k})` additive code `C ≤ (Fin n → F)` (`k ≤ n`)
yields a quantum stabilizer code `[[n, k, d]]_p`. -/
noncomputable def quantumStabilizerCodeOfSelfOrthogonal {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {n k : ℕ} [NeZero n] (hk : k ≤ n) (C : Submodule (ZMod p) (Fin n → F))
    (hso : IsSymplecticSelfOrthogonal p F ω n C)
    (hdim : Module.finrank (ZMod p) C = n - k) :
    QuantumStabilizerCode p F ω n k
      (if k = 0 then
        by classical exact Set.hammingMinDist (C : Set (Fin n → F))
       else
        by classical exact
          (sInf {w | ∃ x ∈ symplecticDual p F ω n C, x ∉ C ∧ hammingNorm x = w})) :=
  QuantumStabilizerCode.ofClassical C hso hdim hk (by
    classical
    let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
    split_ifs with hk0
    · have hC : C ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hdim
        have hn0 := NeZero.ne n
        omega
      have hnt : (C.toAddSubgroup : Set (Fin n → F)).Nontrivial := by
        obtain ⟨x, hx, hx0⟩ := C.toAddSubgroup.bot_or_exists_ne_zero.resolve_left
          (fun h ↦ hC (Submodule.toAddSubgroup_injective h))
        exact ⟨0, C.zero_mem, x, hx, hx0.symm⟩
      rw [← Submodule.coe_toAddSubgroup, extendedMinDist_of_nontrivial (C := C.toAddSubgroup) hnt]
    · have hdual_dim : Module.finrank (ZMod p) (symplecticDual p F ω n C) = n + k := by
        have hd := finrank_add_finrank_symplecticDual p F ω n C
        omega
      have hne : ∃ x ∈ symplecticDual p F ω n C, x ∉ C := by
        by_contra hall
        push Not at hall
        have := Submodule.finrank_mono (hall : symplecticDual p F ω n C ≤ C)
        omega
      obtain ⟨x₀, hx₀d, hx₀c⟩ := hne
      have hne_set : {w | ∃ x ∈ symplecticDual p F ω n C, x ∉ C ∧ hammingNorm x = w}.Nonempty :=
        ⟨hammingNorm x₀, x₀, hx₀d, hx₀c, rfl⟩
      obtain ⟨y₀, hy₀d, hy₀c, hy₀w⟩ := Nat.sInf_mem hne_set
      have hy₀0 : y₀ ≠ 0 := fun h ↦ hy₀c (h ▸ C.zero_mem)
      apply le_antisymm
      · refine le_iInf₂ fun x hx ↦ le_iInf fun _ ↦ ?_
        exact WithTop.coe_le_coe.mpr (Nat.sInf_le ⟨x, hx.1, hx.2, rfl⟩)
      · exact iInf₂_le_of_le y₀ ⟨hy₀d, hy₀c⟩ (iInf_le_of_le hy₀0 (by rw [hy₀w])))

@[simp]
theorem quantumStabilizerCodeOfSelfOrthogonal_stabilizer {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {n k : ℕ} [NeZero n] (hk : k ≤ n) (C : Submodule (ZMod p) (Fin n → F))
    (hso : IsSymplecticSelfOrthogonal p F ω n C)
    (hdim : Module.finrank (ZMod p) C = n - k) :
    (quantumStabilizerCodeOfSelfOrthogonal hk C hso hdim).stabilizer = C := by
  rfl

end QuantumStabilizerDefs

/-! ### Theorem 2.2: Secondary quantum code constructions -/

section SecondaryConstructions

/-- **Theorem 2.2(1)**: If `k > 0` and an `[[n, k, d]]_p` quantum
stabilizer code exists, then an `[[n + 1, k, d]]_p` quantum stabilizer code exists. -/
theorem QuantumStabilizerCode.lengthen {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {n k d : ℕ} [NeZero n] (hk : 0 < k) (Q : QuantumStabilizerCode p F ω n k d) :
    Nonempty (QuantumStabilizerCode p F ω (n + 1) k d) := by
  classical
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  let emb : (Fin n → F) →ₗ[ZMod p] (Fin (n + 1) → F) :=
    { toFun := fun v ↦ Fin.snoc v 0
      map_add' := fun u v ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      map_smul' := fun c v ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp }
  let lastOne : Fin (n + 1) → F := Fin.snoc 0 1
  let S' : Submodule (ZMod p) (Fin (n + 1) → F) :=
    Q.stabilizer.map emb ⊔ Submodule.span (ZMod p) {lastOne}
  have hemb_inj : Function.Injective emb := by
    intro u v huv
    ext i
    simpa [emb] using congrFun huv i.castSucc
  have hlast_ne : lastOne ≠ 0 := by
    intro h
    have : (1 : F) = 0 := by simpa [lastOne] using congrFun h (Fin.last n)
    exact one_ne_zero this
  have hdisj : Disjoint (Q.stabilizer.map emb) (Submodule.span (ZMod p) {lastOne}) := by
    rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_span_singleton,
      Submodule.mem_bot]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, _, rfl⟩, ⟨c, hc⟩⟩
      have hc0 : c • (1 : F) = 0 := by
        simpa [emb, lastOne] using congrFun hc (Fin.last n)
      have hc' : c = 0 := (smul_eq_zero.mp hc0).resolve_right one_ne_zero
      rw [← hc, hc', zero_smul]
    · rintro rfl
      exact ⟨⟨0, Q.stabilizer.zero_mem, map_zero emb⟩, ⟨0, zero_smul _ _⟩⟩
  have hdimS' : Module.finrank (ZMod p) S' = (n + 1) - k := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Q.stabilizer.map emb) (Submodule.span (ZMod p) {lastOne})
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsup
    have h1 : Module.finrank (ZMod p) (Q.stabilizer.map emb) =
        Module.finrank (ZMod p) Q.stabilizer :=
      (Q.stabilizer.equivMapOfInjective emb hemb_inj).symm.finrank_eq
    have h2 : Module.finrank (ZMod p) (Submodule.span (ZMod p) {lastOne}) = 1 :=
      finrank_span_singleton hlast_ne
    have hk_n : k ≤ n := Q.k_le_n
    rw [h1, h2, Q.finrank_stabilizer] at hsup
    change Module.finrank (ZMod p) S' + 0 = (n - k) + 1 at hsup
    omega
  have hsymp_snoc : ∀ (u v : Fin n → F) (a b : F),
      symplecticForm p F ω (n + 1) (Fin.snoc u a) (Fin.snoc v b) =
        symplecticForm p F ω n u v +
          (coordZero p F ω b * coordOne p F ω a - coordZero p F ω a * coordOne p F ω b) := by
    intro u v a b
    simp only [symplecticForm_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hsoS' : IsSymplecticSelfOrthogonal p F ω (n + 1) S' := by
    intro x hx y hy
    rcases Submodule.mem_sup.mp hx with ⟨_, ⟨u, hu, rfl⟩, _, hx2, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨_, ⟨v, hv, rfl⟩, _, hy2, rfl⟩
    rw [Submodule.mem_span_singleton] at hx2 hy2
    rcases hx2 with ⟨a, rfl⟩
    rcases hy2 with ⟨b, rfl⟩
    have h1 : emb u + a • lastOne = Fin.snoc u (algebraMap (ZMod p) F a) := by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp [emb, lastOne, Algebra.smul_def]
    have h2 : emb v + b • lastOne = Fin.snoc v (algebraMap (ZMod p) F b) := by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp [emb, lastOne, Algebra.smul_def]
    rw [h1, h2, hsymp_snoc]
    have huv : symplecticForm p F ω n v u = 0 := Q.selfOrthogonal hu v hv
    simp [huv]
  have hdualS' : ∀ w : Fin (n + 1) → F,
      w ∈ symplecticDual p F ω (n + 1) S' ↔
        Fin.init w ∈ symplecticDual p F ω n Q.stabilizer ∧ coordOne p F ω (w (Fin.last n)) = 0 := by
    intro w
    have hw_eq : w = Fin.snoc (Fin.init w) (w (Fin.last n)) := (Fin.snoc_init_self w).symm
    rw [mem_symplecticDual]
    constructor
    · intro hw
      refine ⟨fun u hu ↦ ?_, ?_⟩
      · have h := hw (emb u) (Submodule.mem_sup_left (Submodule.mem_map_of_mem hu))
        have hemb_eq : emb u = Fin.snoc u 0 := rfl
        rw [hw_eq, hemb_eq, hsymp_snoc] at h
        simpa using h
      · have h := hw lastOne (Submodule.mem_sup_right (Submodule.mem_span_singleton_self lastOne))
        have hlast_eq : lastOne = Fin.snoc 0 1 := rfl
        rw [hw_eq, hlast_eq, hsymp_snoc] at h
        simpa [symplecticForm_apply] using h
    · rintro ⟨hw0, hw1⟩ y hy
      rcases Submodule.mem_sup.mp hy with ⟨_, ⟨u, hu, rfl⟩, _, hy2, rfl⟩
      rw [Submodule.mem_span_singleton] at hy2
      rcases hy2 with ⟨a, rfl⟩
      have h1 : emb u + a • lastOne = Fin.snoc u (algebraMap (ZMod p) F a) := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [emb, lastOne, Algebra.smul_def]
      rw [h1, hw_eq, hsymp_snoc, hw0 u hu]
      simp [hw1]
  have hmemS' : ∀ w : Fin (n + 1) → F,
      w ∈ S' ↔ Fin.init w ∈ Q.stabilizer ∧ coordOne p F ω (w (Fin.last n)) = 0 := by
    intro w
    constructor
    · intro hw
      rcases Submodule.mem_sup.mp hw with ⟨_, ⟨u, hu, rfl⟩, _, hw2, rfl⟩
      rw [Submodule.mem_span_singleton] at hw2
      rcases hw2 with ⟨a, rfl⟩
      have h1 : emb u + a • lastOne = Fin.snoc u (algebraMap (ZMod p) F a) := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [emb, lastOne, Algebra.smul_def]
      rw [h1]
      simpa using hu
    · rintro ⟨hw0, hw1⟩
      have hw_eq : w = emb (Fin.init w) + coordZero p F ω (w (Fin.last n)) • lastOne := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · have hlast := eq_coordZero_add_coordOne_mul (p := p) (ω := ω) (w (Fin.last n))
          rw [hw1, map_zero, zero_mul, add_zero] at hlast
          simpa [emb, lastOne, Algebra.smul_def] using hlast
        · intro j
          simp [emb, lastOne, Fin.init]
      rw [hw_eq]
      exact add_mem (Submodule.mem_sup_left (Submodule.mem_map_of_mem hw0))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hdQ := Q.minDist_eq
  simp only [hk0, ↓reduceIte] at hdQ
  refine ⟨QuantumStabilizerCode.ofClassical S' hsoS' hdimS' (by have hk_n := Q.k_le_n; omega) ?_⟩
  simp only [hk0, ↓reduceIte, hdQ]
  apply le_antisymm
  · refine le_iInf₂ fun w hw ↦ le_iInf fun _ ↦ ?_
    obtain ⟨hwd, hws⟩ := hw
    change w ∈ symplecticDual p F ω (n + 1) S' at hwd
    change w ∈ S' → False at hws
    rw [hdualS'] at hwd
    rw [hmemS'] at hws
    have hnot : Fin.init w ∉ Q.stabilizer := fun h ↦ hws ⟨h, hwd.2⟩
    have hinit0 : Fin.init w ≠ 0 := fun h ↦ hnot (h ▸ Q.stabilizer.zero_mem)
    have hle : hammingNorm (Fin.init w) ≤ hammingNorm w := by
      simp only [hammingNorm]
      refine Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.castSucc) ?_
        (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
      intro j hj
      rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hj.2⟩
    refine (iInf₂_le_of_le (α := WithTop ℕ) (Fin.init w)
      (⟨hwd.1, hnot⟩ : Fin.init w ∈ (symplecticDual p F ω n Q.stabilizer : Set (Fin n → F)) \
        (Q.stabilizer : Set (Fin n → F)))
      (iInf_le_of_le hinit0 le_rfl)).trans ?_
    exact WithTop.coe_le_coe.mpr hle
  · refine le_iInf₂ fun x hx ↦ le_iInf fun hx0 ↦ ?_
    have hemb_d : emb x ∈ symplecticDual p F ω (n + 1) S' := by
      rw [hdualS']
      refine ⟨?_, by simp [emb]⟩
      have hx_eq : Fin.init (emb x) = x := by ext i; simp [emb]
      rw [hx_eq]
      exact hx.1
    have hemb_s : emb x ∉ S' := by
      rw [hmemS']
      rintro ⟨h, _⟩
      have hx_eq : Fin.init (emb x) = x := by ext i; simp [emb]
      rw [hx_eq] at h
      exact hx.2 h
    have hemb0 : emb x ≠ 0 := fun h ↦ hx0 (hemb_inj (h.trans (map_zero emb).symm))
    have hwt : hammingNorm (emb x) = hammingNorm x := by
      apply le_antisymm
      · simp only [hammingNorm]
        refine Finset.card_le_card_of_injOn
          (fun j : Fin (n + 1) ↦ Fin.lastCases 0 id j) ?_ ?_
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
          cases j using Fin.lastCases with
          | last => exfalso; simp [emb] at hj
          | cast i => exact ⟨Finset.mem_univ _, by simpa [emb] using hj.2⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
          cases j₁ using Fin.lastCases with
          | last => exfalso; simp [emb] at hj₁
          | cast i₁ =>
            cases j₂ using Fin.lastCases with
            | last => exfalso; simp [emb] at hj₂
            | cast i₂ =>
              dsimp only at heq
              simp only [Fin.lastCases_castSucc, id_eq] at heq
              exact congrArg Fin.castSucc heq
      · simp only [hammingNorm]
        refine Finset.card_le_card_of_injOn (fun i : Fin n ↦ i.castSucc) ?_
          (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
        intro i hi
        rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, by simpa [emb] using hi.2⟩
    refine (iInf₂_le_of_le (α := WithTop ℕ) (emb x)
      (⟨hemb_d, hemb_s⟩ : emb x ∈ (symplecticDual p F ω (n + 1) S' : Set (Fin (n + 1) → F)) \
        (S' : Set (Fin (n + 1) → F)))
      (iInf_le_of_le hemb0 le_rfl)).trans ?_
    rw [hwt]

/-- **Theorem 2.2(3)**: If `k > 1` and an `[[n, k, d]]_p` quantum
stabilizer code exists, then an `[[n, k - 1, d]]_p` quantum stabilizer code exists. -/
theorem QuantumStabilizerCode.subcode {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {n k d : ℕ} [NeZero n] (hk : 1 < k) (Q : QuantumStabilizerCode p F ω n k d) :
    Nonempty (QuantumStabilizerCode p F ω n (k - 1) d) := by
  classical
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  have hk0 : k ≠ 0 := by omega
  have hk10 : k - 1 ≠ 0 := by omega
  have hdQ := Q.minDist_eq
  simp only [hk0, ↓reduceIte] at hdQ
  have hdual_dim : Module.finrank (ZMod p) (symplecticDual p F ω n Q.stabilizer) = n + k := by
    have hd := finrank_add_finrank_symplecticDual p F ω n Q.stabilizer
    have := Q.finrank_stabilizer
    have := Q.k_le_n
    omega
  have hex_x₀ : ∃ x₀ ∈ symplecticDual p F ω n Q.stabilizer, x₀ ∉ Q.stabilizer ∧
      hammingNorm x₀ = d := by
    have hne : {w | ∃ x ∈ symplecticDual p F ω n Q.stabilizer,
        x ∉ Q.stabilizer ∧ hammingNorm x = w}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hle : symplecticDual p F ω n Q.stabilizer ≤ Q.stabilizer := by
        intro x hx
        by_contra hxc
        exact Set.eq_empty_iff_forall_notMem.mp hempty (hammingNorm x) ⟨x, hx, hxc, rfl⟩
      have := Submodule.finrank_mono hle
      have := Q.finrank_stabilizer
      omega
    obtain ⟨y₀, hy₀d, hy₀c, hy₀w⟩ := Nat.sInf_mem hne
    have hy₀0 : y₀ ≠ 0 := fun h ↦ hy₀c (h ▸ Q.stabilizer.zero_mem)
    have hd_eq : d = sInf {w | ∃ x ∈ symplecticDual p F ω n Q.stabilizer,
        x ∉ Q.stabilizer ∧ hammingNorm x = w} := by
      suffices htop : (d : WithTop ℕ) =
          ((sInf {w | ∃ x ∈ symplecticDual p F ω n Q.stabilizer,
            x ∉ Q.stabilizer ∧ hammingNorm x = w} : ℕ) : WithTop ℕ) from
        WithTop.coe_inj.mp htop
      rw [hdQ]
      apply le_antisymm
      · rw [extendedMinDist_def]
        refine (iInf₂_le_of_le (α := WithTop ℕ) y₀
          (⟨hy₀d, hy₀c⟩ : y₀ ∈ (symplecticDual p F ω n Q.stabilizer : Set (Fin n → F)) \
            (Q.stabilizer : Set (Fin n → F)))
          (iInf_le_of_le (α := WithTop ℕ) hy₀0 le_rfl)).trans ?_
        rw [hy₀w]
      · rw [le_extendedMinDist_iff]
        intro x hx _
        exact WithTop.coe_le_coe.mpr (Nat.sInf_le ⟨x, hx.1, hx.2, rfl⟩)
    exact ⟨y₀, hy₀d, hy₀c, hy₀w.trans hd_eq.symm⟩
  obtain ⟨x₀, hx₀d, hx₀c, hx₀w⟩ := hex_x₀
  have hx₀0 : x₀ ≠ 0 := fun h ↦ hx₀c (h ▸ Q.stabilizer.zero_mem)
  let L0 : Submodule (ZMod p) (Fin n → F) := Submodule.span (ZMod p) {x₀}
  let A : Submodule (ZMod p) (Fin n → F) :=
    symplecticDual p F ω n Q.stabilizer ⊓ symplecticDual p F ω n L0
  let B : Submodule (ZMod p) (Fin n → F) := Q.stabilizer ⊔ L0
  have hB_dim : Module.finrank (ZMod p) B ≤ n - k + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Q.stabilizer L0
    have h2 : Module.finrank (ZMod p) L0 = 1 := finrank_span_singleton hx₀0
    have hk_n : k ≤ n := Q.k_le_n
    rw [h2, Q.finrank_stabilizer, show (Q.stabilizer ⊔ L0) = B from rfl] at h1
    omega
  have hA_dim : n + k - 1 ≤ Module.finrank (ZMod p) A := by
    have hA_eq : A = symplecticDual p F ω n B := by rw [symplecticDual_sup]
    rw [hA_eq]
    have hd := finrank_add_finrank_symplecticDual p F ω n B
    have hk_n := Q.k_le_n
    omega
  have hex_v : ∃ v ∈ A, v ∉ B := by
    by_contra hall
    push Not at hall
    have := Submodule.finrank_mono (hall : A ≤ B)
    have hk_n := Q.k_le_n
    omega
  obtain ⟨v, hvA, hvB⟩ := hex_v
  have hvd : v ∈ symplecticDual p F ω n Q.stabilizer := hvA.1
  have hvx₀ : symplecticForm p F ω n x₀ v = 0 :=
    hvA.2 x₀ (Submodule.mem_span_singleton_self x₀)
  have hvc : v ∉ Q.stabilizer := fun h ↦ hvB (Submodule.mem_sup_left h)
  let S' : Submodule (ZMod p) (Fin n → F) := Q.stabilizer ⊔ Submodule.span (ZMod p) {v}
  have hdimS' : Module.finrank (ZMod p) S' = n - (k - 1) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Q.stabilizer (Submodule.span (ZMod p) {v})
    have hdisj : Q.stabilizer ⊓ Submodule.span (ZMod p) {v} = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hz
      rcases hz with ⟨hzS, c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        apply hvc
        have h1' : (c⁻¹ • (c • v)) ∈ Q.stabilizer := Q.stabilizer.smul_mem c⁻¹ hzS
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1'
    have hv0 : v ≠ 0 := fun h ↦ hvc (h ▸ Q.stabilizer.zero_mem)
    have hk_n : k ≤ n := Q.k_le_n
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hv0, Q.finrank_stabilizer] at h1
    change Module.finrank (ZMod p) S' + 0 = (n - k) + 1 at h1
    omega
  have hsoS' : IsSymplecticSelfOrthogonal p F ω n S' := by
    intro x hx y hy
    rcases Submodule.mem_sup.mp hx with ⟨s₁, hs₁, _, hz₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨s₂, hs₂, _, hz₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hz₁ hz₂
    rcases hz₁ with ⟨c₁, rfl⟩
    rcases hz₂ with ⟨c₂, rfl⟩
    have hsv : symplecticForm p F ω n v s₁ = 0 :=
      isRefl_symplecticForm p F ω n s₁ v (hvd s₁ hs₁)
    have hvs : symplecticForm p F ω n s₂ v = 0 := hvd s₂ hs₂
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Q.selfOrthogonal hs₁ s₂ hs₂, hsv, hvs,
      isAlt_symplecticForm p F ω n v, mul_zero, add_zero]
  refine ⟨QuantumStabilizerCode.ofClassical S' hsoS' hdimS' (by have hk_n := Q.k_le_n; omega) ?_⟩
  simp only [hk10, ↓reduceIte]
  apply le_antisymm
  · rw [hdQ]
    refine le_iInf₂ fun (x : Fin n → F)
      (hx : x ∈ (symplecticDual p F ω n S' : Set (Fin n → F)) \ (S' : Set (Fin n → F))) ↦
      le_iInf fun hx0 ↦ ?_
    have hdual_le : symplecticDual p F ω n S' ≤ symplecticDual p F ω n Q.stabilizer :=
      symplecticDual_antitone p F ω n le_sup_left
    have hnot : x ∉ Q.stabilizer := fun h ↦ hx.2 (Submodule.mem_sup_left h)
    exact iInf₂_le_of_le (α := WithTop ℕ) x
      (⟨hdual_le hx.1, hnot⟩ : x ∈ (symplecticDual p F ω n Q.stabilizer : Set (Fin n → F)) \
        (Q.stabilizer : Set (Fin n → F)))
      (iInf_le_of_le hx0 le_rfl)
  · have hx₀_dual' : x₀ ∈ symplecticDual p F ω n S' := by
      rw [symplecticDual_sup]
      refine ⟨hx₀d, fun z hz ↦ ?_⟩
      rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
        isRefl_symplecticForm p F ω n x₀ v hvx₀, mul_zero]
    have hx₀_not' : x₀ ∉ S' := by
      intro hmem
      rcases Submodule.mem_sup.mp hmem with ⟨s, hs, _, hz, heq⟩
      rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
      by_cases hc : c = 0
      · rw [hc, zero_smul, add_zero] at heq
        exact hx₀c (heq ▸ hs)
      · apply hvB
        have hv_eq : v = c⁻¹ • (x₀ - s) := by
          rw [← heq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [hv_eq]
        exact Submodule.smul_mem _ _ (sub_mem
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₀))
          (Submodule.mem_sup_left hs))
    refine (iInf₂_le_of_le (α := WithTop ℕ) x₀
      (⟨hx₀_dual', hx₀_not'⟩ : x₀ ∈ (symplecticDual p F ω n S' : Set (Fin n → F)) \
        (S' : Set (Fin n → F)))
      (iInf_le_of_le hx₀0 le_rfl)).trans ?_
    rw [hx₀w]

end SecondaryConstructions

end Papers.arxiv_2301_00753
