module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "On the expressive power of
   mod-$p$ linear forms on the Boolean cube", arXiv:2309.14229 (v1),
   https://arxiv.org/abs/2309.14229. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14229.Irreducible
public import Papers.arxiv_2309_14229.Proximity

import PaperLib.Combinatorics.BooleanFunction.LinearForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Overlap Lower Bound from Disjoint Irreducible Extensions

Formalization of Proposition `\label{Obtaining an overlap bounded below}` from Section 3.3 of
Thomas Karam's preprint `arXiv:2309.14229v1`.

## Main declarations

- `exists_eta_subsetOverlap_ge_of_irreducibleSupport_subset`:
  Proposition `\label{Obtaining an overlap bounded below}` for `#Φ ≤ B` (uniform in `ι`).
- `exists_eta_subsetOverlap_ge_of_irreducibleSupport_subset_card_eq`:
  Specialization of Proposition `\label{Obtaining an overlap bounded below}` to `#Φ = B`.
- `overlapCore_fin_three_zmod_three_witness`:
  Concrete intended-domain witness on `Fin 3 → Bool` over `ZMod 3`.

## Source correspondence

- `arXiv:2309.14229v1` (`main.tex`, Section 3.3, lines 516–562):
  - Proposition `\label{Obtaining an overlap bounded below}`:
    `exists_eta_subsetOverlap_ge_of_irreducibleSupport_subset`,
    `exists_eta_subsetOverlap_ge_of_irreducibleSupport_subset_card_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2309_14229

open BooleanCube

/-! ### 1. Partial Linear Forms and Uniform Evaluation Pushforwards -/

section PartialForms

private noncomputable def suppSet {ι : Type*} [Fintype ι] {p : ℕ}
    {Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)} (ψ₀ : ↥Φ)
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) : Finset (ι ⊕ ↥Φ) := by
  classical exact insert (Sum.inr ψ₀) ((linearFormSupport (φ - ψ₀.1)).image Sum.inl)
private lemma mem_suppSet_inl_iff {ι : Type*} [Fintype ι] {p : ℕ}
    {Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)} (ψ₀ : ↥Φ)
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (z : ι) :
    (Sum.inl z : ι ⊕ ↥Φ) ∈ suppSet ψ₀ φ ↔ z ∈ linearFormSupport (φ - ψ₀.1) := by
  classical simp [suppSet]
private lemma mem_suppSet_inr_iff {ι : Type*} [Fintype ι] {p : ℕ}
    {Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)} (ψ₀ ω : ↥Φ)
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    (Sum.inr ω : ι ⊕ ↥Φ) ∈ suppSet ψ₀ φ ↔ ω = ψ₀ := by classical simp [suppSet]
private lemma card_suppSet_le {ι : Type*} [Fintype ι] {p B r k : ℕ}
    {Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)} (ψ₀ : ↥Φ)
    {φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p} (hdist : supportDist ψ₀.1 φ ≤ r)
    (hB : 1 ≤ B) (hBr : B + r ≤ k) : #(suppSet ψ₀ φ) ≤ k := by
  classical
  have hZ : #(linearFormSupport (φ - ψ₀.1)) ≤ r := by rwa [← supportDist_def, supportDist_comm]
  have himg : #((linearFormSupport (φ - ψ₀.1)).image (Sum.inl : ι → ι ⊕ ↥Φ)) ≤
      #(linearFormSupport (φ - ψ₀.1)) := Finset.card_image_le
  have hins : #(suppSet ψ₀ φ) ≤
      #((linearFormSupport (φ - ψ₀.1)).image (Sum.inl : ι → ι ⊕ ↥Φ)) + 1 :=
    Finset.card_insert_le _ _
  omega
private noncomputable def partForm {ι : Type*} [Fintype ι] {p : ℕ}
    {Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)} (ψ₀ : ↥Φ)
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (S : Finset (ι ⊕ ↥Φ)) :
    (ι → ZMod p) →ₗ[ZMod p] ZMod p := by
  classical exact (if Sum.inr ψ₀ ∈ S then ψ₀.1 else 0) +
    ∑ z ∈ (linearFormSupport (φ - ψ₀.1)).filter (fun z ↦ (Sum.inl z : ι ⊕ ↥Φ) ∈ S),
      ((φ - ψ₀.1) (Pi.single z 1)) • coordForm p z
private lemma partForm_empty {ι : Type*} [Fintype ι] {p : ℕ}
    {Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)} (ψ₀ : ↥Φ)
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) : partForm ψ₀ φ ∅ = 0 := by classical simp [partForm]
private lemma sum_partForm_eq_of_partition {ι : Type*} [Fintype ι] {p n : ℕ}
    {Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)} (ψ₀ : ↥Φ)
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (Q : Fin n → Finset (ι ⊕ ↥Φ))
    (hdisj : Pairwise fun i j ↦ Disjoint (Q i) (Q j))
    (hcov : ∀ e, e ∈ suppSet ψ₀ φ → ∃ i, e ∈ Q i) : ∑ i : Fin n, partForm ψ₀ φ (Q i) = φ := by
  classical
  have hsum_ite : ∀ e ∈ suppSet ψ₀ φ, ∀ M : (ι → ZMod p) →ₗ[ZMod p] ZMod p,
      (∑ i : Fin n, if e ∈ Q i then M else 0) = M := fun e he M ↦ by
    rcases hcov e he with ⟨i₀, hi₀⟩
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ ite_eq_right_iff.mpr fun hmem ↦
      False.elim (Finset.disjoint_left.mp (hdisj hj) hmem hi₀))
      (fun h ↦ absurd (Finset.mem_univ i₀) h), ite_eq_left_iff.mpr fun h ↦ absurd hi₀ h]
  have hinr : (Sum.inr ψ₀ : ι ⊕ ↥Φ) ∈ suppSet ψ₀ φ := (mem_suppSet_inr_iff ψ₀ ψ₀ φ).mpr rfl
  have hinl : ∀ z ∈ linearFormSupport (φ - ψ₀.1), (Sum.inl z : ι ⊕ ↥Φ) ∈ suppSet ψ₀ φ :=
    fun z hz ↦ (mem_suppSet_inl_iff ψ₀ φ z).mpr hz
  have hpart : ∀ i : Fin n, partForm ψ₀ φ (Q i) = (if Sum.inr ψ₀ ∈ Q i then ψ₀.1 else 0) +
      ∑ z ∈ linearFormSupport (φ - ψ₀.1),
        if (Sum.inl z : ι ⊕ ↥Φ) ∈ Q i then ((φ - ψ₀.1) (Pi.single z 1)) • coordForm p z else 0 :=
    fun i ↦ by rw [partForm, Finset.sum_filter]
  calc ∑ i : Fin n, partForm ψ₀ φ (Q i)
      = (∑ i : Fin n, if Sum.inr ψ₀ ∈ Q i then ψ₀.1 else 0) + ∑ z ∈ linearFormSupport (φ - ψ₀.1),
          ∑ i : Fin n, if (Sum.inl z : ι ⊕ ↥Φ) ∈ Q i then
            ((φ - ψ₀.1) (Pi.single z 1)) • coordForm p z else 0 := by
          simp_rw [hpart, Finset.sum_add_distrib]; rw [Finset.sum_comm]
    _ = ψ₀.1 + ∑ z ∈ linearFormSupport (φ - ψ₀.1),
          ((φ - ψ₀.1) (Pi.single z 1)) • coordForm p z := by
          rw [hsum_ite _ hinr]; exact congrArg (ψ₀.1 + ·)
            (Finset.sum_congr rfl fun z hz ↦ hsum_ite _ (hinl z hz) _)
    _ = φ := by
          apply LinearMap.ext; intro v; rw [LinearMap.add_apply, LinearMap.sum_apply]
          have hmul : (∑ z ∈ linearFormSupport (φ - ψ₀.1),
              (((φ - ψ₀.1) (Pi.single z 1)) • coordForm p z) v) =
              ∑ z ∈ linearFormSupport (φ - ψ₀.1), v z * (φ - ψ₀.1) (Pi.single z 1) :=
            Finset.sum_congr rfl fun z _ ↦ by simp [coordForm_apply, mul_comm]
          rw [hmul, ← linearForm_apply_eq_sum_support (φ - ψ₀.1) v, LinearMap.sub_apply,
            add_sub_cancel]

private noncomputable def termEval {ι : Type*} {p : ℕ}
    {Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)} (ψ₀ : ↥Φ) (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    ∀ e : ι ⊕ ↥Φ, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e → ZMod p
  | Sum.inl z, b => by classical exact (φ - ψ₀.1) (Pi.single z 1) * boolToZMod p b.down
  | Sum.inr ω, val => by classical exact if ω = ψ₀ then val else 0

private noncomputable def evalPart {ι : Type*} {p : ℕ}
    {Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)} (ψ₀ : ↥Φ)
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (S : Finset (ι ⊕ ↥Φ))
    (y : ∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1) : ZMod p :=
  ∑ e : S, termEval ψ₀ φ e.1 (y e)

private lemma evalPart_comp_restrict {ι : Type*} [Fintype ι] {p : ℕ}
    {Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)} (ψ₀ : ↥Φ)
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) {S : Finset (ι ⊕ ↥Φ)} (hST : S ⊆ suppSet ψ₀ φ)
    (x : ι → Bool) : evalPart ψ₀ φ S (fun e : S ↦ coordPlusFormsFamily p Φ e.1 x) =
      partForm ψ₀ φ S (cubeVec p x) := by
  classical
  let g : ι ⊕ ↥Φ → ZMod p := fun e ↦ termEval ψ₀ φ e (coordPlusFormsFamily p Φ e x)
  rw [show evalPart ψ₀ φ S (fun e : S ↦ coordPlusFormsFamily p Φ e.1 x) = ∑ e ∈ S, g e from
    Finset.sum_coe_sort S g]
  set R : Finset (ι ⊕ ↥Φ) := if Sum.inr ψ₀ ∈ S then {Sum.inr ψ₀} else ∅
  set L : Finset (ι ⊕ ↥Φ) :=
    ((linearFormSupport (φ - ψ₀.1)).filter fun z ↦ (Sum.inl z : ι ⊕ ↥Φ) ∈ S).image Sum.inl
  have hsplit : S = R ∪ L := by
    ext (z | ω)
    · have hnotR : (Sum.inl z : ι ⊕ ↥Φ) ∉ R := by dsimp only [R]; split_ifs <;> simp
      simp only [Finset.mem_union, hnotR, false_or, L, Finset.mem_image, Finset.mem_filter,
        Sum.inl.injEq, exists_eq_right]
      exact ⟨fun h ↦ ⟨(mem_suppSet_inl_iff ψ₀ φ z).mp (hST h), h⟩, fun h ↦ h.2⟩
    · have hnotL : (Sum.inr ω : ι ⊕ ↥Φ) ∉ L := by simp [L]
      simp only [Finset.mem_union, hnotL, or_false, R]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hω := (mem_suppSet_inr_iff ψ₀ ω φ).mp (hST h); subst hω; simp [h]
      · split_ifs at h with hin
        · rw [Finset.mem_singleton, Sum.inr.injEq] at h; exact h ▸ hin
        · simp at h
  have hdisj : Disjoint R L := Finset.disjoint_left.mpr fun e heR heL ↦ by
    dsimp only [R] at heR; split_ifs at heR with hin
    · rw [Finset.mem_singleton] at heR; subst heR; simp [L] at heL
    · simp at heR
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h)]
  have hR : (∑ e ∈ R, g e) = (if Sum.inr ψ₀ ∈ S then ψ₀.1 else 0) (cubeVec p x) := by
    dsimp only [R]; split_ifs with hin
    · rw [Finset.sum_singleton]; dsimp only [g, termEval, coordPlusFormsFamily_inr]; simp
    · simp
  rw [hR, partForm, LinearMap.add_apply, LinearMap.sum_apply]
  refine congrArg₂ (· + ·) (by split_ifs <;> rfl) (Finset.sum_congr (by ext z; simp) fun z _ ↦ ?_)
  dsimp only [g, termEval, coordPlusFormsFamily_inl]
  rw [LinearMap.smul_apply, coordForm_cubeVec, smul_eq_mul]

private lemma inv_two_pow_le_inv_prime {p : ℕ} (hp : p.Prime) :
    ((2 : ℝ)⁻¹) ^ (p - 1) ≤ (p : ℝ)⁻¹ := by
  have hp1 : 1 ≤ p := hp.one_le
  have hle_nat : p ≤ 2 ^ (p - 1) := by have := Nat.lt_two_pow_self (n := p - 1); omega
  rw [inv_pow]; exact inv_anti₀ (Nat.cast_pos.mpr hp.pos) (by exact_mod_cast hle_nat)

private lemma uniformFintype_map_toReal_eq_card_div {α β : Type*} [Fintype α] [Nonempty α]
    [DecidableEq β] (g : α → β) (v : β) : (((PMF.uniformFintype α).map g) v).toReal =
      (#(Finset.univ.filter fun y : α ↦ g y = v) : ℝ) / (Fintype.card α : ℝ) := by
  classical
  have htsum : ((PMF.uniformFintype α).map g) v =
      ∑ y : α, if g y = v then ((Fintype.card α : ℝ≥0∞))⁻¹ else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun y _ ↦ by simp [PMF.uniformFintype_apply, eq_comm]
  rw [htsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

private lemma pmf_eq_uniformFintype_of_const {β : Type*} [Fintype β]
    (q : PMF β) (hconst : ∀ b₁ b₂ : β, (q b₁).toReal = (q b₂).toReal) (b : β) :
    (q b).toReal = (Fintype.card β : ℝ)⁻¹ := by
  have heq : (∑ x : β, (q x).toReal) = (Fintype.card β : ℝ) * (q b).toReal :=
    (Finset.sum_congr rfl fun x _ ↦ hconst x b).trans
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  exact eq_inv_of_mul_eq_one_right (heq ▸ PMF.sum_toReal_eq_one q)

private lemma uniformFintype_map_evalPart_ge {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    {Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)} [DecidableEq (ι ⊕ ↥Φ)] (ψ₀ : ↥Φ)
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) {S : Finset (ι ⊕ ↥Φ)} (hST : S ⊆ suppSet ψ₀ φ)
    (v : ZMod p) (hex : ∃ x₀ : ι → Bool, partForm ψ₀ φ S (cubeVec p x₀) = v) :
    have _ : Nonempty (∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1) :=
      ⟨fun e ↦ coordPlusFormsFamily p Φ e.1 (fun _ ↦ false)⟩
    ((2 : ℝ)⁻¹) ^ (p - 1) ≤
      (((PMF.uniformFintype (∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1)).map
        (evalPart ψ₀ φ S)) v).toReal := by
  intro _; have hp : p.Prime := Fact.out
  by_cases hin : Sum.inr ψ₀ ∈ S
  · let e₀ : S := ⟨Sum.inr ψ₀, hin⟩
    let getZ (y : ∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1) : ZMod p := y e₀
    let putZ (z : ZMod p) : coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e₀.1 := z
    let shift (d : ZMod p) (y : ∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1) :=
      Function.update y e₀ (putZ (getZ y + d))
    have hshift_getZ : ∀ y d, getZ (shift d y) = getZ y + d := fun y d ↦ by
      dsimp only [getZ, shift]; rw [Function.update_self]
    have hshift_eval : ∀ y d, evalPart ψ₀ φ S (shift d y) = evalPart ψ₀ φ S y + d := by
      intro y d; dsimp only [evalPart]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
      have h0 : termEval ψ₀ φ e₀.1 (shift d y e₀) = termEval ψ₀ φ e₀.1 (y e₀) + d := by
        change termEval ψ₀ φ (Sum.inr ψ₀) (getZ (shift d y)) =
          termEval ψ₀ φ (Sum.inr ψ₀) (getZ y) + d
        rw [hshift_getZ]; simp [termEval]
      have hrest : (∑ e ∈ Finset.univ.erase e₀, termEval ψ₀ φ e.1 (shift d y e)) =
          ∑ e ∈ Finset.univ.erase e₀, termEval ψ₀ φ e.1 (y e) :=
        Finset.sum_congr rfl fun e he ↦ by
          dsimp only [shift]; rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
      rw [h0, hrest]; ring
    have hshift_add : ∀ y d₁ d₂, shift d₁ (shift d₂ y) = shift (d₂ + d₁) y := fun y d₁ d₂ ↦ by
      ext e; by_cases he : e = e₀
      · subst he; change getZ (shift d₁ (shift d₂ y)) = getZ (shift (d₂ + d₁) y)
        rw [hshift_getZ, hshift_getZ, hshift_getZ, add_assoc]
      · dsimp only [shift]
        rw [Function.update_of_ne he, Function.update_of_ne he, Function.update_of_ne he]
    have hshift_zero : ∀ y, shift 0 y = y := fun y ↦ by
      ext e; by_cases he : e = e₀
      · subst he; change getZ (shift 0 y) = getZ y; rw [hshift_getZ, add_zero]
      · dsimp only [shift]; rw [Function.update_of_ne he]
    have hconst : ∀ v₁ v₂ : ZMod p,
        (((PMF.uniformFintype (∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1)).map
          (evalPart ψ₀ φ S)) v₁).toReal =
        (((PMF.uniformFintype (∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1)).map
          (evalPart ψ₀ φ S)) v₂).toReal := fun v₁ v₂ ↦ by
      simp only [uniformFintype_map_toReal_eq_card_div]; congr 2
      refine Finset.card_bij (fun y _ ↦ shift (v₂ - v₁) y)
        (fun y hy ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hshift_eval, (Finset.mem_filter.mp hy).2, add_sub_cancel]⟩)
        (fun y₁ _ y₂ _ hupd ↦ by
          simpa [hshift_add, hshift_zero] using congrArg (shift (v₁ - v₂)) hupd)
        fun y hy ↦ ⟨shift (v₁ - v₂) y, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hshift_eval, (Finset.mem_filter.mp hy).2, add_sub_cancel]⟩,
          by simp [hshift_add, hshift_zero]⟩
    rw [pmf_eq_uniformFintype_of_const _ hconst v, ZMod.card]; exact inv_two_pow_le_inv_prime hp
  · classical
    let projS : (ι → Bool) → (∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1) :=
      fun x e ↦ coordPlusFormsFamily p Φ e.1 x
    have hall_inl : ∀ e : S, ∃ z : ι, ∃ hz : (Sum.inl z : ι ⊕ ↥Φ) ∈ S, e = ⟨Sum.inl z, hz⟩ := by
      rintro ⟨z | ω, he⟩
      · exact ⟨z, he, rfl⟩
      · exact False.elim (hin (((mem_suppSet_inr_iff ψ₀ ω φ).mp (hST he)) ▸ he))
    let getB (y : ∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1)
        (i : ι) (hi : (Sum.inl i : ι ⊕ ↥Φ) ∈ S) : Bool := (y ⟨Sum.inl i, hi⟩).down
    let valAt (y : ∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1) (i : ι) : Bool :=
      if hi : (Sum.inl i : ι ⊕ ↥Φ) ∈ S then getB y i hi else false
    let toggle (y : ∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1)
        (x : ι → Bool) : ι → Bool := fun i ↦ Bool.xor (x i) (valAt y i)
    have htoggle_inv : ∀ y x, toggle y (toggle y x) = x := fun y x ↦ by
      ext i; dsimp only [toggle]; cases x i <;> cases valAt y i <;> rfl
    have htoggle_hit : ∀ y₁ y₂ x, projS x = y₁ → projS (toggle y₂ (toggle y₁ x)) = y₂ := by
      intro y₁ y₂ x hx; ext e; obtain ⟨z, hz, rfl⟩ := hall_inl e
      have hxz : x z = getB y₁ z hz := congrArg ULift.down (congrFun hx ⟨Sum.inl z, hz⟩)
      apply ULift.ext
      change Bool.xor (Bool.xor (x z) (valAt y₁ z)) (valAt y₂ z) = getB y₂ z hz
      rw [show valAt y₁ z = getB y₁ z hz by simp [valAt, hz],
        show valAt y₂ z = getB y₂ z hz by simp [valAt, hz], hxz]
      cases getB y₁ z hz <;> cases getB y₂ z hz <;> rfl
    have hproj_const : ∀ y₁ y₂,
        (((PMF.uniformFintype (ι → Bool)).map projS) y₁).toReal =
          (((PMF.uniformFintype (ι → Bool)).map projS) y₂).toReal := fun y₁ y₂ ↦ by
      simp only [uniformFintype_map_toReal_eq_card_div]; congr 2
      refine Finset.card_bij (fun x _ ↦ toggle y₂ (toggle y₁ x))
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          htoggle_hit y₁ y₂ x (Finset.mem_filter.mp hx).2⟩)
        (fun x₁ _ x₂ _ heq ↦ by
          simpa only [Function.comp_apply, htoggle_inv] using congrArg (toggle y₁ ∘ toggle y₂) heq)
        fun x hx ↦ ⟨toggle y₁ (toggle y₂ x), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          htoggle_hit y₂ y₁ x (Finset.mem_filter.mp hx).2⟩, by
            ext i; dsimp only [toggle]
            cases x i <;> cases valAt y₁ i <;> cases valAt y₂ i <;> rfl⟩
    have hpmf_eq : (PMF.uniformFintype (ι → Bool)).map projS =
        PMF.uniformFintype (∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1) := by
      ext y; refine (ENNReal.toReal_eq_toReal_iff'
        (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
      rw [pmf_eq_uniformFintype_of_const _ hproj_const y, PMF.uniformFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hmap_comp : (PMF.uniformFintype
        (∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1)).map (evalPart ψ₀ φ S) =
        (PMF.uniformFintype (ι → Bool)).map (fun x ↦ partForm ψ₀ φ S (cubeVec p x)) := by
      rw [← hpmf_eq, PMF.map_comp]; congr 1; funext x; exact evalPart_comp_restrict ψ₀ φ hST x
    rw [hmap_comp, uniformFintype_map_toReal_eq_card_div, Fintype.card_fun, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat, ← cubeProb_def]
    exact (inv_two_pow_le_cubeProb_linearForm_of_ne_zero (partForm ψ₀ φ S) v).resolve_left
      (cubeProb_pos_iff.mpr hex).ne'

end PartialForms

/-! ### 2. Conditional Fiber Approximation Step -/

section ConditionalStep

private lemma filter_eq_nonempty_of_lt_subsetProb {ι β : Type*} [Countable ι] [DecidableEq β]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (V : (ι → Bool) → β) (y : β)
    {c : ℝ} (hc : 0 ≤ c) (hlt : c < subsetProb A hA (fun x ↦ V x = y)) :
    (A.filter fun x ↦ V x = y).Nonempty := by
  have hp : 0 < subsetProb A hA (fun x ↦ V x = y) := lt_of_le_of_lt hc hlt
  rwa [subsetProb_eq_card_filter_div, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hA.card_pos),
    Nat.cast_pos, Finset.card_pos] at hp

private lemma mul_subsetPushPMF_filter_toReal {ι α β : Type*} [Countable ι] [DecidableEq β]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (U : (ι → Bool) → α) (V : (ι → Bool) → β)
    (y : β) (hy : (A.filter fun x ↦ V x = y).Nonempty) (u : α) :
    subsetProb A hA (fun x ↦ V x = y) *
        ((subsetPushPMF (A.filter fun x ↦ V x = y) hy U) u).toReal =
      subsetProb A hA (fun x ↦ U x = u ∧ V x = y) := by
  classical
  rw [subsetPushPMF_toReal_apply]; simp_rw [subsetProb_eq_card_filter_div]
  rw [show ((A.filter fun x ↦ V x = y).filter fun x ↦ U x = u) =
      A.filter fun x ↦ U x = u ∧ V x = y by ext x; simp only [Finset.mem_filter]; tauto]
  have hne : (#(A.filter fun x ↦ V x = y) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.card_pos.ne'
  field_simp [hne]

private lemma pmfTV_cond_uniform_le_of_disjoint_irreducibleSupport {ι κ : Type*} [Countable ι]
    [Fintype κ] [DecidableEq κ] {D : κ → Type*} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    {η : ℝ} (hη : 0 < η) {k : ℕ} (f : ∀ a : κ, (ι → Bool) → D a)
    (A : Finset (ι → Bool)) (hA : A.Nonempty) {S W : Finset κ} (hSW : Disjoint S W)
    (hS : S.Nonempty) (hSWk : #S + #W ≤ k)
    (hSI : Disjoint S (irreducibleSupport A hA f k η)) (w : ∀ b : W, D b.1)
    (hw_gt : η ^ ((1 : ℝ) / 2) < subsetProb A hA (fun x ↦ (fun b : W ↦ f b.1 x) = w)) :
    let V : (ι → Bool) → (∀ b : W, D b.1) := fun x b ↦ f b.1 x
    let U : (ι → Bool) → (∀ a : S, D a.1) := fun x a ↦ f a.1 x
    have hw_ne : (A.filter fun x ↦ V x = w).Nonempty :=
      filter_eq_nonempty_of_lt_subsetProb A hA V w (Real.rpow_nonneg hη.le _) hw_gt
    have _ : Nonempty (∀ a : S, D a.1) := ⟨U (Classical.choose hA)⟩
    pmfTV (subsetPushPMF (A.filter fun x ↦ V x = w) hw_ne U)
        (PMF.uniformFintype (∀ a : S, D a.1)) ≤ 2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) := by
  intro V U hw_ne _; set A_w := A.filter fun x ↦ V x = w
  have hneg_eq : InformationTheory.pmfNegentropyReal (subsetPushPMF A_w hw_ne U) =
      subsetFamilyNegentropy A_w hw_ne f S := by
    rw [subsetFamilyNegentropy_eq_subsetNegentropy, subsetNegentropy_def, subsetPushPMF_def]
  have hcond : subsetFamilyCondNegentropy A hA f S W ≤ 2 * (k : ℝ) * η :=
    (subsetFamilyCondNegentropy_le_of_disjoint_irreducibleSupport A hA f hη hSW
      (le_trans hS.card_pos (Nat.le_add_right _ _)) hSWk hSI).trans
      (mul_le_mul_of_nonneg_right (by linarith) hη.le)
  have hmul_le : η ^ ((1 : ℝ) / 2) * subsetFamilyNegentropy A_w hw_ne f S ≤ 2 * (k : ℝ) * η :=
    (mul_le_mul_of_nonneg_right hw_gt.le (subsetFamilyNegentropy_nonneg _ _ _ _)).trans
      ((subsetProb_eq_card_filter_div A hA (fun x ↦ V x = w)) ▸
        (mul_subsetFamilyNegentropy_cond_le_subsetFamilyCondNegentropy A hA f S W w hw_ne).trans
          hcond)
  have hJ_le : subsetFamilyNegentropy A_w hw_ne f S ≤ 2 * (k : ℝ) * η ^ ((1 : ℝ) / 2) := by
    refine le_of_mul_le_mul_left (hmul_le.trans_eq ?_) (Real.rpow_pos_of_pos hη _)
    calc 2 * (k : ℝ) * η = 2 * (k : ℝ) * (η ^ ((1 : ℝ) / 2) * η ^ ((1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hη]; norm_num
      _ = η ^ ((1 : ℝ) / 2) * (2 * (k : ℝ) * η ^ ((1 : ℝ) / 2)) := by ring
  have hsqrt : Real.sqrt (4 * (k : ℝ) * η ^ ((1 : ℝ) / 2)) =
      2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) := by
    rw [show 4 * (k : ℝ) * η ^ ((1 : ℝ) / 2) =
        (2 : ℝ) ^ 2 * ((k : ℝ) * η ^ ((1 : ℝ) / 2)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_mul (Nat.cast_nonneg k),
      Real.sqrt_eq_rpow (η ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hη.le]; norm_num; ring
  exact (pmfTV_uniformFintype_le_sqrt _).trans
    (hneg_eq ▸ (Real.sqrt_le_sqrt (by linarith)).trans_eq hsqrt)

private lemma card_pi_coordPlusExtCod_le {ι : Type*} {p k : ℕ} [NeZero p] (hp2 : 2 ≤ p)
    (Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)) [DecidableEq (ι ⊕ ↥Φ)]
    {W : Finset (ι ⊕ ↥Φ)} (hWk : #W ≤ k) :
    (Fintype.card (∀ e : W, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1) : ℝ) ≤ (p : ℝ) ^ k := by
  have hle_each : ∀ z : ι ⊕ ↥Φ,
      Fintype.card (coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) z) ≤ p := fun z ↦ by
    rcases z with i | ω <;> [simpa using hp2; simp [ZMod.card]]
  exact_mod_cast (by
    rw [Fintype.card_pi]
    exact ((Finset.prod_le_prod fun e _ ↦ hle_each e.1).trans_eq (by simp)).trans
      (Nat.pow_le_pow_right (by omega) hWk))

private lemma subsetProb_eq_sum_fibers {ι β : Type*} [Countable ι]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (V : (ι → Bool) → β)
    (G : Finset β) (Q : (ι → Bool) → Prop) :
    subsetProb A hA (fun x ↦ V x ∈ G ∧ Q x) =
      ∑ w ∈ G, subsetProb A hA (fun x ↦ Q x ∧ V x = w) := by
  classical
  simp_rw [subsetProb_eq_card_filter_div, ← Finset.sum_div]; congr 1
  have hpart : (A.filter fun x ↦ V x ∈ G ∧ Q x) =
      G.biUnion (fun w ↦ A.filter fun x ↦ Q x ∧ V x = w) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hxA, hxG, hQ⟩ ↦ ⟨V x, hxG, hxA, hQ, rfl⟩,
      fun ⟨w, hwG, hxA, hQ, hVw⟩ ↦ ⟨hxA, hVw ▸ hwG, hQ⟩⟩
  rw [hpart, Finset.card_biUnion]
  · simp
  · intro w₁ _ w₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      hne ((Finset.mem_filter.mp hx1).2.2.symm.trans (Finset.mem_filter.mp hx2).2.2)

private lemma single_step_subsetProb_ge {ι : Type*} [Fintype ι] {p k : ℕ} [Fact p.Prime]
    {η : ℝ} (hη : 0 < η)
    (hδ₁_le : 2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ)⁻¹) ^ (p - 1))
    {Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)} (ψ₀ : ↥Φ)
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (hTk : #(suppSet ψ₀ φ) ≤ k)
    {S W : Finset (ι ⊕ ↥Φ)} (hST : S ⊆ suppSet ψ₀ φ) (hWT : W ⊆ suppSet ψ₀ φ)
    (hSW : Disjoint S W) (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (hS_irr : Disjoint S (irreducibleSupport A hA (coordPlusFormsFamily p Φ) k η))
    (predW : (∀ e : W, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1) → Prop)
    (v : ZMod p) (hex : ∃ x₀ : ι → Bool, partForm ψ₀ φ S (cubeVec p x₀) = v) :
    ((2 : ℝ)⁻¹) ^ (p - 1) *
        subsetProb A hA (fun x ↦ predW (fun e : W ↦ coordPlusFormsFamily p Φ e.1 x)) -
        (2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) + (p : ℝ) ^ k * η ^ ((1 : ℝ) / 2)) ≤
      subsetProb A hA (fun x ↦ predW (fun e : W ↦ coordPlusFormsFamily p Φ e.1 x) ∧
        partForm ψ₀ φ S (cubeVec p x) = v) := by
  classical
  let F := coordPlusFormsFamily p Φ; have hp : p.Prime := Fact.out
  set a : ℝ := ((2 : ℝ)⁻¹) ^ (p - 1)
  set δ₁ : ℝ := 2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4)
  set δ₂ : ℝ := (p : ℝ) ^ k * η ^ ((1 : ℝ) / 2)
  have hδ₁_nn : 0 ≤ δ₁ := by positivity
  have hδ₂_nn : 0 ≤ δ₂ := by positivity
  have ha_le1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let V : (ι → Bool) → (∀ e : W, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1) := fun x e ↦ F e.1 x
  set P_prev : ℝ := subsetProb A hA (fun x ↦ predW (V x))
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · rcases hex with ⟨x₀, hx₀⟩; rw [partForm_empty, LinearMap.zero_apply] at hx₀; subst hx₀
    have heq : subsetProb A hA (fun x ↦ predW (V x) ∧ partForm ψ₀ φ ∅ (cubeVec p x) = 0) =
        P_prev := by congr 1; ext x; simp [partForm_empty]
    rw [heq]; linarith [mul_le_of_le_one_left (subsetProb_nonneg A hA (fun x ↦ predW (V x))) ha_le1]
  · have hSWk : #S + #W ≤ k := (Finset.card_union_of_disjoint hSW).symm.le.trans
      ((Finset.card_le_card (Finset.union_subset hST hWT)).trans hTk)
    have _ : ∀ z : ι ⊕ ↥Φ, DecidableEq (coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) z) :=
      fun _ ↦ Classical.decEq _
    let GW := (Finset.univ : Finset (∀ e : W, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1)).filter
      predW
    let GW_heavy := GW.filter fun w ↦ η ^ ((1 : ℝ) / 2) < subsetProb A hA (fun x ↦ V x = w)
    let GW_light := GW.filter fun w ↦ subsetProb A hA (fun x ↦ V x = w) ≤ η ^ ((1 : ℝ) / 2)
    have hP_sum : P_prev = ∑ w ∈ GW, subsetProb A hA (fun x ↦ V x = w) := by
      simpa [GW, P_prev] using subsetProb_eq_sum_fibers A hA V GW (fun _ ↦ True)
    have hlight_le : (∑ w ∈ GW_light, subsetProb A hA (fun x ↦ V x = w)) ≤ δ₂ :=
      (Finset.sum_le_sum fun w hw ↦ (Finset.mem_filter.mp hw).2).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]
            exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ GW_light)
              (Real.rpow_nonneg hη.le _)).trans (mul_le_mul_of_nonneg_right
              (card_pi_coordPlusExtCod_le hp.two_le Φ ((Finset.card_le_card hWT).trans hTk))
              (Real.rpow_nonneg hη.le _)))
    have hsplit_GW : (∑ w ∈ GW_heavy, subsetProb A hA (fun x ↦ V x = w)) +
        (∑ w ∈ GW_light, subsetProb A hA (fun x ↦ V x = w)) = P_prev := by
      rw [hP_sum, ← Finset.sum_union]
      · congr 1; ext w; simp only [GW_heavy, GW_light, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hw ↦
          (lt_or_ge (η ^ ((1 : ℝ) / 2)) (subsetProb A hA (fun x ↦ V x = w))).imp
            (fun h ↦ ⟨hw, h⟩) (fun h ↦ ⟨hw, h⟩)⟩
      · exact Finset.disjoint_left.mpr fun w hw1 hw2 ↦
          not_le_of_gt (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
    have hfiber_ge : ∀ w ∈ GW_heavy,
        (a - δ₁) * subsetProb A hA (fun x ↦ V x = w) ≤
          subsetProb A hA (fun x ↦ partForm ψ₀ φ S (cubeVec p x) = v ∧ V x = w) := by
      intro w hw; have hw_gt := (Finset.mem_filter.mp hw).2
      have hw_ne := filter_eq_nonempty_of_lt_subsetProb A hA V w (Real.rpow_nonneg hη.le _) hw_gt
      let U : (ι → Bool) → (∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1) :=
        fun x e ↦ F e.1 x
      have _ : Nonempty (∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1) :=
        ⟨U (Classical.choose hA)⟩
      have htv_S := pmfTV_cond_uniform_le_of_disjoint_irreducibleSupport hη F A hA hSW hS_ne hSWk
        hS_irr w hw_gt
      let q_cond := subsetPushPMF (A.filter fun x ↦ V x = w) hw_ne
        (fun x ↦ partForm ψ₀ φ S (cubeVec p x))
      let q_unif := (PMF.uniformFintype (∀ e : S, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1)).map
        (evalPart ψ₀ φ S)
      have hq_eq : q_cond = (subsetPushPMF (A.filter fun x ↦ V x = w) hw_ne U).map
          (evalPart ψ₀ φ S) := by
        dsimp only [q_cond]; rw [← subsetPushPMF_comp]; congr 1
        funext x; exact (evalPart_comp_restrict ψ₀ φ hST x).symm
      have htv_val : |(q_cond v).toReal - (q_unif v).toReal| ≤ δ₁ := by
        have hle_tv : |(q_cond v).toReal - (q_unif v).toReal| ≤ pmfTV q_cond q_unif := by
          rw [pmfTV_def]
          exact Finset.single_le_sum (f := fun d : ZMod p ↦ |(q_cond d).toReal - (q_unif d).toReal|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v)
        exact hle_tv.trans (hq_eq ▸ (pmfTV_map_le _ _ (evalPart ψ₀ φ S)).trans htv_S)
      have hunif_ge : a ≤ (q_unif v).toReal := uniformFintype_map_evalPart_ge ψ₀ φ hST v hex
      have hq_ge : a - δ₁ ≤ (q_cond v).toReal := by linarith [(abs_le.mp htv_val).1, hunif_ge]
      have hmul_le := mul_le_mul_of_nonneg_left hq_ge (subsetProb_nonneg A hA (fun x ↦ V x = w))
      rw [mul_comm] at hmul_le
      exact hmul_le.trans_eq (mul_subsetPushPMF_filter_toReal A hA _ V w hw_ne v)
    have hsum_heavy : (a - δ₁) * (P_prev - δ₂) ≤
        subsetProb A hA (fun x ↦ predW (V x) ∧ partForm ψ₀ φ S (cubeVec p x) = v) := by
      rw [show subsetProb A hA (fun x ↦ predW (V x) ∧ partForm ψ₀ φ S (cubeVec p x) = v) =
        ∑ w ∈ GW, subsetProb A hA (fun x ↦ partForm ψ₀ φ S (cubeVec p x) = v ∧ V x = w) by
          simpa [GW] using subsetProb_eq_sum_fibers A hA V GW
            (fun x ↦ partForm ψ₀ φ S (cubeVec p x) = v)]
      exact (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hδ₁_le)).trans
        ((Finset.mul_sum _ _ _).trans_le ((Finset.sum_le_sum hfiber_ge).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ GW)
            fun _ _ _ ↦ subsetProb_nonneg _ _ _)))
    have h1 : δ₁ * P_prev ≤ δ₁ := mul_le_of_le_one_right hδ₁_nn (subsetProb_le_one A hA _)
    have h2 : (a - δ₁) * δ₂ ≤ δ₂ := mul_le_of_le_one_left hδ₂_nn (by linarith)
    linarith [show (a - δ₁) * (P_prev - δ₂) = a * P_prev - δ₁ * P_prev - (a - δ₁) * δ₂ by ring]
private lemma exists_val_pigeonhole_subsetProb {ι : Type*} [Countable ι] {p : ℕ} [NeZero p]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (E : (ι → Bool) → Prop) (g : (ι → Bool) → ZMod p) :
    ∃ v : ZMod p, (p : ℝ)⁻¹ * subsetProb A hA E ≤ subsetProb A hA (fun x ↦ E x ∧ g x = v) := by
  classical
  have hsum : (∑ v : ZMod p, subsetProb A hA (fun x ↦ E x ∧ g x = v)) = subsetProb A hA E := by
    simpa [and_comm] using (subsetProb_eq_sum_fibers A hA g (Finset.univ : Finset (ZMod p)) E).symm
  by_contra! hlt
  have hstrict := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ZMod p)) fun v _ ↦ hlt v
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hp_ne, one_mul, hsum] at hstrict
  exact lt_irrefl _ hstrict

end ConditionalStep

/-! ### 3. Proposition `\label{Obtaining an overlap bounded below}` -/

section OverlapCoreTheorem

private lemma subsetOverlap_ge_of_suppSet_partition {ι : Type*} [Fintype ι] {p k m : ℕ}
    [Fact p.Prime] (hm : 2 ≤ m) {η t : ℝ} (hη : 0 < η) (ht_pos : 0 < t)
    (hδ₁_le : 2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) ≤ ((2 : ℝ)⁻¹) ^ (p - 1))
    (hm_err_lt : ((m + 1 : ℕ) : ℝ) *
      (2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) + (p : ℝ) ^ k * η ^ ((1 : ℝ) / 2)) <
        (((2 : ℝ)⁻¹) ^ (p - 1)) ^ m * t)
    {Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)}
    (ψ₀ : ↥Φ) (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) (hTk : #(suppSet ψ₀ φ) ≤ k)
    (A : Fin m → Finset (ι → Bool)) (hA : ∀ i, (A i).Nonempty)
    (T₀ : Finset (ι ⊕ ↥Φ)) (P : Fin (m + 1) → Finset (ι ⊕ ↥Φ)) (owner : Fin (m + 1) → Fin m)
    (hT₀_sub : T₀ ⊆ suppSet ψ₀ φ) (hP_sub : ∀ s, P s ⊆ suppSet ψ₀ φ)
    (hdisj_T₀_P : ∀ s, Disjoint T₀ (P s)) (hdisj_P : Pairwise fun s₁ s₂ ↦ Disjoint (P s₁) (P s₂))
    (hP_irr : ∀ (s : Fin (m + 1)) (j : Fin m), j ≠ owner s →
      Disjoint (P s) (irreducibleSupport (A j) (hA j) (coordPlusFormsFamily p Φ) k η))
    (hQ_sum : ∀ x : ι → Bool,
      partForm ψ₀ φ T₀ (cubeVec p x) + ∑ s : Fin (m + 1), partForm ψ₀ φ (P s) (cubeVec p x) =
        φ (cubeVec p x))
    (hdiam_φ₀ : subsetDiam A hA (fun x ↦ partForm ψ₀ φ T₀ (cubeVec p x)) ≤ η) :
    (((2 : ℝ)⁻¹) ^ (p - 1)) ^ (m + 1) - (p : ℝ) * (t + 2 * η + ((m + 1 : ℕ) : ℝ) *
      (2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) + (p : ℝ) ^ k * η ^ ((1 : ℝ) / 2))) ≤
      subsetOverlap A hA (fun x ↦ φ (cubeVec p x)) := by
  classical
  have hp : p.Prime := Fact.out; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  set a : ℝ := ((2 : ℝ)⁻¹) ^ (p - 1)
  have ha_pos : 0 < a := by positivity
  have ha_le1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set err : ℝ := 2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) + (p : ℝ) ^ k * η ^ ((1 : ℝ) / 2)
  have herr_nn : 0 ≤ err := by positivity
  let F := coordPlusFormsFamily p Φ; let t₀ : Fin m := ⟨0, by omega⟩
  let p₀ : ZMod p → ℝ := fun u ↦
    subsetProb (A t₀) (hA t₀) (fun x ↦ partForm ψ₀ φ T₀ (cubeVec p x) = u)
  let U : Finset (ZMod p) := Finset.univ.filter fun u ↦ t + η ≤ p₀ u
  have hp_T₀_ge : ∀ (u : ZMod p) (j : Fin m),
      p₀ u - η ≤ subsetProb (A j) (hA j) (fun x ↦ partForm ψ₀ φ T₀ (cubeVec p x) = u) := by
    intro u j
    have htv := (subsetTV_le_subsetDiam A hA (fun x ↦ partForm ψ₀ φ T₀ (cubeVec p x)) j t₀).trans
      hdiam_φ₀
    linarith [(abs_le.mp ((abs_subsetProb_sub_le_subsetTV (A j) (hA j) (A t₀) (hA t₀)
      (fun x ↦ partForm ψ₀ φ T₀ (cubeVec p x)) u).trans htv)).1]
  have hind : ∀ u ∈ U, ∀ (n : ℕ) (hn : n ≤ m + 1),
      ∃ v : Fin n → ZMod p, ∀ j : Fin m, a ^ n * (p₀ u - η) - (n : ℝ) * err ≤
        subsetProb (A j) (hA j) (fun x ↦ partForm ψ₀ φ T₀ (cubeVec p x) = u ∧
          ∀ r : Fin n, partForm ψ₀ φ (P ⟨r.1, by omega⟩) (cubeVec p x) = v r) := by
    intro u hu n; induction n with
    | zero => intro _; exact ⟨Fin.elim0, fun j ↦ by simpa using hp_T₀_ge u j⟩
    | succ n ih =>
      intro hn; obtain ⟨v_prev, hv_prev⟩ := ih (by omega); let r_cur : Fin (m + 1) := ⟨n, hn⟩
      let E_prev : (ι → Bool) → Prop := fun x ↦ partForm ψ₀ φ T₀ (cubeVec p x) = u ∧
        ∀ r : Fin n, partForm ψ₀ φ (P ⟨r.1, by omega⟩) (cubeVec p x) = v_prev r
      have hu_ge : t ≤ p₀ u - η := by linarith [(Finset.mem_filter.mp hu).2]
      have hpos_owner : 0 < subsetProb (A (owner r_cur)) (hA (owner r_cur)) E_prev := by
        have h1 : a ^ m * t ≤ a ^ n * (p₀ u - η) :=
          mul_le_mul (pow_le_pow_of_le_one ha_pos.le ha_le1 (by omega : n ≤ m))
            hu_ge ht_pos.le (pow_nonneg ha_pos.le n)
        have h2 : (n : ℝ) * err ≤ ((m + 1 : ℕ) : ℝ) * err :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ m + 1)) herr_nn
        linarith [hv_prev (owner r_cur)]
      obtain ⟨v_next, hv_owner⟩ := exists_val_pigeonhole_subsetProb
        (A (owner r_cur)) (hA (owner r_cur)) E_prev (fun x ↦ partForm ψ₀ φ (P r_cur) (cubeVec p x))
      have hex_next : ∃ x₀ : ι → Bool, partForm ψ₀ φ (P r_cur) (cubeVec p x₀) = v_next := by
        have hpos_next : 0 < subsetProb (A (owner r_cur)) (hA (owner r_cur))
            (fun x ↦ E_prev x ∧ partForm ψ₀ φ (P r_cur) (cubeVec p x) = v_next) :=
          lt_of_lt_of_le (mul_pos (inv_pos.mpr hp_pos) hpos_owner) hv_owner
        rw [subsetProb_eq_card_filter_div,
          div_pos_iff_of_pos_right (Nat.cast_pos.mpr (hA (owner r_cur)).card_pos),
          Nat.cast_pos, Finset.card_pos] at hpos_next
        rcases hpos_next with ⟨x₀, hx₀⟩; exact ⟨x₀, (Finset.mem_filter.mp hx₀).2.2⟩
      let W_cur : Finset (ι ⊕ ↥Φ) :=
        T₀ ∪ (Finset.univ.filter fun s : Fin (m + 1) ↦ s.1 < n).biUnion P
      have hW_sub : W_cur ⊆ suppSet ψ₀ φ :=
        Finset.union_subset hT₀_sub (Finset.biUnion_subset.mpr fun s _ ↦ hP_sub s)
      have hSW : Disjoint (P r_cur) W_cur := by
        refine Finset.disjoint_union_right.mpr ⟨(hdisj_T₀_P r_cur).symm, ?_⟩
        rw [Finset.disjoint_biUnion_right]; intro s hs
        exact hdisj_P fun h ↦ (Finset.mem_filter.mp hs).2.ne' (congrArg Fin.val h)
      have hPr_W : ∀ r : Fin n, P ⟨r.1, by omega⟩ ⊆ W_cur := fun r ↦
        (Finset.subset_biUnion_of_mem P
          (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨r.1, by omega⟩, r.2⟩)).trans
          Finset.subset_union_right
      let predW : (∀ e : W_cur, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1) → Prop :=
        fun w ↦ evalPart ψ₀ φ T₀ (fun e : T₀ ↦ w ⟨e.1, Finset.subset_union_left e.2⟩) = u ∧
          ∀ r : Fin n, evalPart ψ₀ φ (P ⟨r.1, by omega⟩) (fun e ↦ w ⟨e.1, hPr_W r e.2⟩) = v_prev r
      have hE_iff : ∀ x : ι → Bool, E_prev x ↔ predW (fun e : W_cur ↦ F e.1 x) := fun x ↦ by
        dsimp only [E_prev, predW]; rw [evalPart_comp_restrict ψ₀ φ hT₀_sub x]
        exact and_congr_right' (forall_congr' fun r ↦
          by rw [evalPart_comp_restrict ψ₀ φ (hP_sub ⟨r.1, by omega⟩) x])
      refine ⟨Fin.snoc (α := fun _ ↦ ZMod p) v_prev v_next, fun j ↦ ?_⟩
      have hev_eq : subsetProb (A j) (hA j) (fun x ↦ partForm ψ₀ φ T₀ (cubeVec p x) = u ∧
          ∀ r : Fin (n + 1), partForm ψ₀ φ (P ⟨r.1, by omega⟩) (cubeVec p x) =
            Fin.snoc (α := fun _ ↦ ZMod p) v_prev v_next r) =
          subsetProb (A j) (hA j)
            (fun x ↦ E_prev x ∧ partForm ψ₀ φ (P r_cur) (cubeVec p x) = v_next) := by
        congr 1; ext x; simp only [E_prev, and_assoc]
        refine and_congr_right' ⟨fun hall ↦ ⟨fun r ↦ ?_, ?_⟩, fun ⟨hinit, hlast⟩ r ↦ ?_⟩
        · simpa [Fin.snoc_castSucc] using hall r.castSucc
        · simpa [r_cur, Fin.snoc_last] using hall (Fin.last n)
        · cases r using Fin.lastCases <;>
            [simpa [r_cur, Fin.snoc_last] using hlast; simpa [Fin.snoc_castSucc] using hinit _]
      rw [hev_eq]
      have hstep_j : a * subsetProb (A j) (hA j) E_prev - err ≤ subsetProb (A j) (hA j)
          (fun x ↦ E_prev x ∧ partForm ψ₀ φ (P r_cur) (cubeVec p x) = v_next) := by
        by_cases hj : j = owner r_cur
        · subst hj
          have h1 : a * subsetProb (A (owner r_cur)) (hA (owner r_cur)) E_prev ≤
              (p : ℝ)⁻¹ * subsetProb (A (owner r_cur)) (hA (owner r_cur)) E_prev :=
            mul_le_mul_of_nonneg_right (inv_two_pow_le_inv_prime hp)
              (subsetProb_nonneg (A (owner r_cur)) (hA (owner r_cur)) E_prev)
          linarith [hv_owner, herr_nn]
        · have hstep := single_step_subsetProb_ge hη hδ₁_le ψ₀ φ hTk (hP_sub r_cur) hW_sub hSW
            (A j) (hA j) (hP_irr r_cur j hj) predW v_next hex_next
          have heq1 : subsetProb (A j) (hA j) (fun x ↦ predW (fun e : W_cur ↦ F e.1 x)) =
              subsetProb (A j) (hA j) E_prev := by congr 1; ext x; exact (hE_iff x).symm
          have heq2 : subsetProb (A j) (hA j) (fun x ↦ predW (fun e : W_cur ↦ F e.1 x) ∧
              partForm ψ₀ φ (P r_cur) (cubeVec p x) = v_next) = subsetProb (A j) (hA j)
              (fun x ↦ E_prev x ∧ partForm ψ₀ φ (P r_cur) (cubeVec p x) = v_next) := by
            congr 1; ext x; exact and_congr_left' (hE_iff x).symm
          rwa [heq1, heq2] at hstep
      have hmul := mul_le_mul_of_nonneg_left (hv_prev j) ha_pos.le
      have hcast : ((n + 1 : ℕ) : ℝ) * err = (n : ℝ) * err + err := by push_cast; ring
      have han : a * ((n : ℝ) * err) ≤ (n : ℝ) * err :=
        mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg n) herr_nn) ha_le1
      rw [pow_succ', hcast]; linarith
  let v_choice : ZMod p → (Fin (m + 1) → ZMod p) := fun u ↦
    if hu : u ∈ U then Classical.choose (hind u hu (m + 1) le_rfl) else 0
  have hv_spec : ∀ u ∈ U, ∀ j : Fin m, a ^ (m + 1) * (p₀ u - η) - ((m + 1 : ℕ) : ℝ) * err ≤
      subsetProb (A j) (hA j) (fun x ↦ partForm ψ₀ φ T₀ (cubeVec p x) = u ∧
        ∀ r : Fin (m + 1), partForm ψ₀ φ (P r) (cubeVec p x) = v_choice u r) := fun u hu j ↦ by
    have hv_eq : v_choice u = Classical.choose (hind u hu (m + 1) le_rfl) := by simp [v_choice, hu]
    simpa only [hv_eq, Fin.eta] using Classical.choose_spec (hind u hu (m + 1) le_rfl) j
  let E_full : ZMod p → (ι → Bool) → Prop := fun u x ↦ partForm ψ₀ φ T₀ (cubeVec p x) = u ∧
    ∀ r : Fin (m + 1), partForm ψ₀ φ (P r) (cubeVec p x) = v_choice u r
  let d_of : ZMod p → ZMod p := fun u ↦ u + ∑ r : Fin (m + 1), v_choice u r
  have hoverlap_ge_sum : (∑ u ∈ U, (a ^ (m + 1) * (p₀ u - η) - ((m + 1 : ℕ) : ℝ) * err)) ≤
      subsetOverlap A hA (fun x ↦ φ (cubeVec p x)) := by
    rw [subsetOverlap_eq (by omega : 0 < m)]
    let huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨t₀, Finset.mem_univ _⟩
    have hfiber_le : ∀ d : ZMod p, (∑ u ∈ U.filter (fun u ↦ d_of u = d),
        (a ^ (m + 1) * (p₀ u - η) - ((m + 1 : ℕ) : ℝ) * err)) ≤ Finset.univ.inf' huniv_ne
          (fun j : Fin m ↦ subsetProb (A j) (hA j) (fun x ↦ φ (cubeVec p x) = d)) := by
      intro d; rw [Finset.le_inf'_iff]; intro j _
      refine (Finset.sum_le_sum fun u hu ↦ hv_spec u (Finset.mem_filter.mp hu).1 j).trans ?_
      simp_rw [subsetProb_eq_card_filter_div, ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [← Nat.cast_sum, Nat.cast_le, ← Finset.card_biUnion]
      · refine Finset.card_le_card fun x hx ↦ ?_
        rcases Finset.mem_biUnion.mp hx with ⟨u, hu_filt, hxu⟩
        rw [Finset.mem_filter] at hu_filt hxu ⊢
        exact ⟨hxu.1, by
          rw [← hQ_sum x, hxu.2.1, ← hu_filt.2]; exact congrArg (u + ·)
            (Finset.sum_congr rfl fun r _ ↦ hxu.2.2 r)⟩
      · intro u₁ _ u₂ _ hne; exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          hne ((Finset.mem_filter.mp hx1).2.1.symm.trans (Finset.mem_filter.mp hx2).2.1)
    have hsum_d := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) fun d _ ↦ hfiber_le d
    rwa [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)] at hsum_d
  have hp₀_sum : ∑ u : ZMod p, p₀ u = 1 := by
    simp_rw [p₀, ← subsetPushPMF_toReal_apply]; exact PMF.sum_toReal_eq_one _
  have hsum_U_ge : 1 - (p : ℝ) * (t + η) ≤ ∑ u ∈ U, p₀ u := by
    have hcomp_le : (∑ u ∈ Finset.univ \ U, p₀ u) ≤ (p : ℝ) * (t + η) :=
      (Finset.sum_le_sum (g := fun _ ↦ t + η) fun u hu ↦ by
        have hlt : ¬ (t + η ≤ p₀ u) := fun hle ↦ (Finset.mem_sdiff.mp hu).2 (by simp [U, hle])
        linarith).trans (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_univ (Finset.univ \ U)).trans_eq (ZMod.card p))
            (by positivity))
    have htot : (∑ u ∈ U, p₀ u) + (∑ u ∈ Finset.univ \ U, p₀ u) = 1 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ U), hp₀_sum]
    linarith
  have ha_pow_le1 : a ^ (m + 1) ≤ 1 := pow_le_one₀ ha_pos.le ha_le1
  have hU_card_le : (#U : ℝ) ≤ p := by exact_mod_cast (Finset.card_le_univ U).trans_eq (ZMod.card p)
  have hlin : (∑ u ∈ U, (a ^ (m + 1) * (p₀ u - η) - ((m + 1 : ℕ) : ℝ) * err)) =
      a ^ (m + 1) * (∑ u ∈ U, p₀ u) - (#U : ℝ) * (a ^ (m + 1) * η + ((m + 1 : ℕ) : ℝ) * err) := by
    simp_rw [mul_sub, sub_sub]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hsum_U_ge (pow_nonneg ha_pos.le (m + 1))
  have h2 : a ^ (m + 1) * ((p : ℝ) * (t + η)) ≤ (p : ℝ) * (t + η) :=
    mul_le_of_le_one_left (by positivity) ha_pow_le1
  have h3 : (#U : ℝ) * (a ^ (m + 1) * η + ((m + 1 : ℕ) : ℝ) * err) ≤
      (p : ℝ) * (η + ((m + 1 : ℕ) : ℝ) * err) :=
    (mul_le_mul_of_nonneg_right hU_card_le (by positivity)).trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_le_of_le_one_left hη.le ha_pow_le1]) hp_pos.le)
  linarith [hoverlap_ge_sum, hlin]

/-- **Obtaining an overlap bounded below**: for every prime `p`, integers `k ≥ 1` and `m ≥ 2`,
and every `ν > 0`, there exists `η₀ > 0` depending only on `p`, `k`, `m`, and `ν` (uniform across
all finite index types `ι` and all `B ≥ 1`, `r ≥ 0` with `B + r ≤ k`) such that for every
`η ∈ (0, η₀)`, every set `Φ` of at most `B` mod-`p` linear forms, every `m`-tuple `A` of nonempty
subsets of `{0, 1}^ι`, and pairwise disjoint subsets `I₀, I 0, …, I (m - 1)` of `ι ⊕ ↥Φ` covering
the `(≤ k)`-irreducible supports with `subsetDiam A hA I₀ ≤ η`, every
`φ ∈ ⋃ ψ ∈ Φ, supportBall ψ r` satisfies
`2 ^ (-(m + 1)(p - 1)) - ν ≤ subsetOverlap A hA (fun x ↦ φ (cubeVec p x))`. -/
theorem exists_eta_subsetOverlap_ge_of_irreducibleSupport_subset.{u} (p : ℕ) [Fact p.Prime]
    {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) {ν : ℝ} (hν : 0 < ν) :
    ∃ η₀ > 0, ∀ {η : ℝ}, η ∈ Set.Ioo 0 η₀ →
      ∀ {B r : ℕ}, 1 ≤ B → B + r ≤ k →
      ∀ {ι : Type u} [Fintype ι] (Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)),
        #Φ ≤ B →
        ∀ (A : Fin m → Finset (ι → Bool)) (hA : ∀ t, (A t).Nonempty)
          (I₀ : Finset (ι ⊕ ↥Φ)) (I : Fin m → Finset (ι ⊕ ↥Φ)),
          (∀ t, Disjoint I₀ (I t)) → Pairwise (fun t₁ t₂ ↦ Disjoint (I t₁) (I t₂)) →
          (∀ t, by
            classical
            exact irreducibleSupport (A t) (hA t) (coordPlusFormsFamily p Φ) k η ⊆ I₀ ∪ I t) →
          (by
            classical
            exact subsetDiam A hA (fun x (z : I₀) ↦ coordPlusFormsFamily p Φ z.1 x) ≤ η) →
          ∀ φ ∈ ⋃ ψ ∈ Φ, supportBall ψ r,
            ((2 : ℝ)⁻¹) ^ ((m + 1) * (p - 1)) - ν ≤
              subsetOverlap A hA (fun x ↦ φ (cubeVec p x)) := by
  have hp : p.Prime := Fact.out; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  set a : ℝ := ((2 : ℝ)⁻¹) ^ (p - 1)
  have ha_pos : 0 < a := by positivity
  have ha_le1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set M_const : ℝ := 2 * Real.sqrt (k : ℝ) + (p : ℝ) ^ k
  have hM_pos : 0 < M_const := by have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; positivity
  let τ : ℝ := min (1 / 2) (min (a ^ m / (2 * ((m + 1 : ℕ) : ℝ) * M_const))
    (ν / ((p : ℝ) * (3 + ((m + 1 : ℕ) : ℝ) * M_const))))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨τ ^ 20, pow_pos hτ_pos 20, ?_⟩
  intro η ⟨hη, hη_lt⟩ B r hB hBr ι _ Φ _hΦB A hA I₀ I hdisj₀ hdisjI hirr hdiam φ hφ_mem
  classical
  set t : ℝ := η ^ ((1 : ℝ) / 20); have ht_pos : 0 < t := Real.rpow_pos_of_pos hη _
  have ht_lt_τ : t < τ := by
    have h1 := Real.rpow_lt_rpow hη.le hη_lt (by norm_num : (0 : ℝ) < 1 / 20)
    have hτ20 : (τ ^ 20) ^ ((1 : ℝ) / 20) = τ := by
      rw [← Real.rpow_natCast τ 20, ← Real.rpow_mul hτ_pos.le]; norm_num
    rwa [hτ20] at h1
  have ht_lt1 : t < 1 := by linarith [ht_lt_τ.trans_le (min_le_left _ _)]
  have ht_condB : t < a ^ m / (2 * ((m + 1 : ℕ) : ℝ) * M_const) :=
    ht_lt_τ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht_condC : t < ν / ((p : ℝ) * (3 + ((m + 1 : ℕ) : ℝ) * M_const)) :=
    ht_lt_τ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ht5 : η ^ ((1 : ℝ) / 4) = t ^ 5 := by
    dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num
  have ht10 : η ^ ((1 : ℝ) / 2) = t ^ 10 := by
    dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num
  have ht20 : η = t ^ 20 := by
    dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num
  have hη_le_t : η ≤ t := by
    simpa [ht20] using pow_le_pow_of_le_one ht_pos.le ht_lt1.le (by omega : 1 ≤ 20)
  have ht2_le_t : t ^ 2 ≤ t := by
    simpa using pow_le_pow_of_le_one ht_pos.le ht_lt1.le (by omega : 1 ≤ 2)
  set err : ℝ := 2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) + (p : ℝ) ^ k * η ^ ((1 : ℝ) / 2)
  have herr_nn : 0 ≤ err := by positivity
  have herr_le : err ≤ M_const * t ^ 2 := by
    dsimp only [err, M_const]; rw [ht5, ht10]
    have h1 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht_pos.le ht_lt1.le (by omega : 2 ≤ 5))
      (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (k : ℝ))
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht_pos.le ht_lt1.le (by omega : 2 ≤ 10))
      (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ k)
    linarith
  have hm_err_lt : ((m + 1 : ℕ) : ℝ) * err < a ^ m * t := by
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) * M_const)).mp
      ht_condB
    have hmul_t := mul_lt_mul_of_pos_right hmul ht_pos
    have h1 := mul_le_mul_of_nonneg_left herr_le (Nat.cast_nonneg (m + 1))
    linarith [mul_nonneg (Nat.cast_nonneg (m + 1)) herr_nn,
      show t * (2 * ((m + 1 : ℕ) : ℝ) * M_const) * t =
        2 * (((m + 1 : ℕ) : ℝ) * (M_const * t ^ 2)) by ring]
  have hδ₁_le : 2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) ≤ a := by
    have ham_le_a : a ^ m ≤ a := by
      simpa using pow_le_pow_of_le_one ha_pos.le ha_le1 (by omega : 1 ≤ m)
    have h1 : 2 * Real.sqrt (k : ℝ) * η ^ ((1 : ℝ) / 4) ≤ err := by
      dsimp only [err]; linarith [show (0 : ℝ) ≤ (p : ℝ) ^ k * η ^ ((1 : ℝ) / 2) by positivity]
    have h2 := le_mul_of_one_le_left herr_nn
      (by exact_mod_cast (by omega : 1 ≤ m + 1) : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
    linarith [(mul_le_of_le_one_right (pow_nonneg ha_pos.le m) ht_lt1.le).trans ham_le_a]
  obtain ⟨ψ, hψ, hball⟩ := Set.mem_iUnion₂.mp hφ_mem
  let ψ₀ : ↥Φ := ⟨ψ, hψ⟩; let T := suppSet ψ₀ φ
  have hTk : #T ≤ k := card_suppSet_le ψ₀ (mem_supportBall_iff.mp hball) hB hBr
  let T₀ : Finset (ι ⊕ ↥Φ) := T ∩ I₀
  let P : Fin (m + 1) → Finset (ι ⊕ ↥Φ) :=
    Fin.snoc (fun s : Fin m ↦ T ∩ I s) (T \ (I₀ ∪ Finset.univ.biUnion I))
  let owner : Fin (m + 1) → Fin m := Fin.snoc id ⟨0, by omega⟩
  let Q : Fin (m + 2) → Finset (ι ⊕ ↥Φ) := Fin.cons T₀ P
  have hT₀_sub : T₀ ⊆ T := Finset.inter_subset_left
  have hP_sub : ∀ s : Fin (m + 1), P s ⊆ T := fun s ↦ by
    cases s using Fin.lastCases <;> simp [P, Finset.sdiff_subset]
  have hdisj_T₀_P : ∀ s : Fin (m + 1), Disjoint T₀ (P s) := fun s ↦ by
    cases s using Fin.lastCases with
    | last =>
      simp only [P, Fin.snoc_last, T₀]
      exact Disjoint.mono_left Finset.inter_subset_right
        (disjoint_sdiff_self_right.mono_left Finset.subset_union_left)
    | cast j =>
      simp only [P, Fin.snoc_castSucc, T₀]
      exact (hdisj₀ j).mono Finset.inter_subset_right Finset.inter_subset_right
  have hdisj_P : Pairwise fun s₁ s₂ : Fin (m + 1) ↦ Disjoint (P s₁) (P s₂) := by
    have hlast_cast : ∀ j : Fin m, Disjoint (P (Fin.last m)) (P j.castSucc) := fun j ↦ by
      simp only [P, Fin.snoc_last, Fin.snoc_castSucc]
      exact Disjoint.mono_right Finset.inter_subset_right (disjoint_sdiff_self_left.mono_right
        ((Finset.subset_biUnion_of_mem I (Finset.mem_univ j)).trans Finset.subset_union_right))
    intro s₁ s₂ hne; cases s₁ using Fin.lastCases <;> cases s₂ using Fin.lastCases
    · exact absurd rfl hne
    · exact hlast_cast _
    · exact (hlast_cast _).symm
    · simp only [P, Fin.snoc_castSucc]
      exact (hdisjI fun h ↦ hne (congrArg Fin.castSucc h)).mono
        Finset.inter_subset_right Finset.inter_subset_right
  have hP_irr : ∀ (s : Fin (m + 1)) (j : Fin m), j ≠ owner s →
      Disjoint (P s) (irreducibleSupport (A j) (hA j) (coordPlusFormsFamily p Φ) k η) := by
    intro s j hj; refine Disjoint.mono_right (hirr j) ?_; cases s using Fin.lastCases
    · simp only [P, Fin.snoc_last]
      exact disjoint_sdiff_self_left.mono_right (Finset.union_subset Finset.subset_union_left
        ((Finset.subset_biUnion_of_mem I (Finset.mem_univ j)).trans Finset.subset_union_right))
    · rename_i i; simp only [owner, Fin.snoc_castSucc, id_eq] at hj
      simp only [P, Fin.snoc_castSucc]
      exact Disjoint.mono_left Finset.inter_subset_right
        (Finset.disjoint_union_right.mpr ⟨(hdisj₀ i).symm, hdisjI hj.symm⟩)
  have hQ_sum : ∀ x : ι → Bool,
      partForm ψ₀ φ T₀ (cubeVec p x) + ∑ s : Fin (m + 1), partForm ψ₀ φ (P s) (cubeVec p x) =
        φ (cubeVec p x) := by
    have hQ_disj : Pairwise fun i j : Fin (m + 2) ↦ Disjoint (Q i) (Q j) := by
      intro i j hij; cases i using Fin.cases <;> cases j using Fin.cases
      · exact absurd rfl hij
      · simpa [Q] using hdisj_T₀_P _
      · simpa [Q] using (hdisj_T₀_P _).symm
      · simpa [Q] using hdisj_P fun h ↦ hij (congrArg Fin.succ h)
    have hQ_cov : ∀ e, e ∈ T → ∃ i, e ∈ Q i := fun e he ↦ by
      by_cases he0 : e ∈ I₀
      · exact ⟨0, Finset.mem_inter.mpr ⟨he, he0⟩⟩
      · by_cases heI : ∃ j : Fin m, e ∈ I j
        · rcases heI with ⟨j, hj⟩
          exact ⟨j.castSucc.succ, by simp [Q, P, Finset.mem_inter.mpr ⟨he, hj⟩]⟩
        · refine ⟨(Fin.last m).succ, ?_⟩
          simp only [Q, Fin.cons_succ, P, Fin.snoc_last, Finset.mem_sdiff, Finset.mem_union,
            Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨he, fun h ↦ h.elim he0 heI⟩
    intro x; have hlin := congrArg (fun L : (ι → ZMod p) →ₗ[ZMod p] ZMod p ↦ L (cubeVec p x))
      (sum_partForm_eq_of_partition ψ₀ φ Q hQ_disj hQ_cov)
    rwa [LinearMap.sum_apply, Fin.sum_univ_succ] at hlin
  have hdiam_φ₀ : subsetDiam A hA (fun x ↦ partForm ψ₀ φ T₀ (cubeVec p x)) ≤ η := by
    let proj₀ : (∀ z : I₀, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) z.1) →
        (∀ e : T₀, coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) e.1) :=
      fun y e ↦ y ⟨e.1, (Finset.mem_inter.mp e.2).2⟩
    have hcomp : (fun x ↦ partForm ψ₀ φ T₀ (cubeVec p x)) =
        (evalPart ψ₀ φ T₀ ∘ proj₀) ∘ (fun x (z : I₀) ↦ coordPlusFormsFamily p Φ z.1 x) := by
      funext x; exact (evalPart_comp_restrict ψ₀ φ hT₀_sub x).symm
    rw [hcomp]; exact (subsetDiam_comp_le A hA _ _).trans hdiam
  have hpart_bound : a ^ (m + 1) - (p : ℝ) * (t + 2 * η + ((m + 1 : ℕ) : ℝ) * err) ≤
      subsetOverlap A hA (fun x ↦ φ (cubeVec p x)) :=
    subsetOverlap_ge_of_suppSet_partition hm hη ht_pos hδ₁_le hm_err_lt
      ψ₀ φ hTk A hA T₀ P owner hT₀_sub hP_sub hdisj_T₀_P hdisj_P hP_irr hQ_sum hdiam_φ₀
  have ha_pow_eq : a ^ (m + 1) = ((2 : ℝ)⁻¹) ^ ((m + 1) * (p - 1)) := by
    dsimp only [a]; rw [← pow_mul, mul_comm]
  have herr_nu : (p : ℝ) * (t + 2 * η + ((m + 1 : ℕ) : ℝ) * err) ≤ ν := by
    have hmul := (lt_div_iff₀
      (by positivity : (0 : ℝ) < (p : ℝ) * (3 + ((m + 1 : ℕ) : ℝ) * M_const))).mp ht_condC
    have herr_t : err ≤ M_const * t := herr_le.trans (mul_le_mul_of_nonneg_left ht2_le_t hM_pos.le)
    have h1 : t + 2 * η + ((m + 1 : ℕ) : ℝ) * err ≤ (3 + ((m + 1 : ℕ) : ℝ) * M_const) * t := by
      linarith [mul_le_mul_of_nonneg_left herr_t (Nat.cast_nonneg (m + 1))]
    exact (mul_le_mul_of_nonneg_left h1 hp_pos.le).trans
      (by linarith [show (p : ℝ) * ((3 + ((m + 1 : ℕ) : ℝ) * M_const) * t) =
        t * ((p : ℝ) * (3 + ((m + 1 : ℕ) : ℝ) * M_const)) by ring])
  rw [← ha_pow_eq]; linarith [hpart_bound, herr_nu]

/-- Exact-cardinality `#Φ = B` specialization of
`exists_eta_subsetOverlap_ge_of_irreducibleSupport_subset`: for every prime `p`, integers `k ≥ 1`
and `m ≥ 2`, and `ν > 0`, there exists `η₀ > 0` depending only on `p`, `k`, `m`, and `ν` such that
for every `η ∈ (0, η₀)`, integers `B ≥ 1` and `r ≥ 0` with `B + r ≤ k`, every set `Φ` of size
`#Φ = B` mod-`p` linear forms, every `m`-tuple `A` of nonempty subsets of `{0, 1}^ι`, and pairwise
disjoint subsets `I₀, I 0, …, I (m - 1)` of `ι ⊕ ↥Φ` covering the `(≤ k)`-irreducible supports with
`subsetDiam A hA I₀ ≤ η`, every `φ ∈ ⋃ ψ ∈ Φ, supportBall ψ r` satisfies
`2 ^ (-(m + 1)(p - 1)) - ν ≤ subsetOverlap A hA (fun x ↦ φ (cubeVec p x))`. -/
theorem exists_eta_subsetOverlap_ge_of_irreducibleSupport_subset_card_eq.{u} (p : ℕ) [Fact p.Prime]
    {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) {ν : ℝ} (hν : 0 < ν) :
    ∃ η₀ > 0, ∀ {η : ℝ}, η ∈ Set.Ioo 0 η₀ →
      ∀ {B r : ℕ}, 1 ≤ B → B + r ≤ k →
      ∀ {ι : Type u} [Fintype ι] (Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)),
        #Φ = B →
        ∀ (A : Fin m → Finset (ι → Bool)) (hA : ∀ t, (A t).Nonempty)
          (I₀ : Finset (ι ⊕ ↥Φ)) (I : Fin m → Finset (ι ⊕ ↥Φ)),
          (∀ t, Disjoint I₀ (I t)) → Pairwise (fun t₁ t₂ ↦ Disjoint (I t₁) (I t₂)) →
          (∀ t, by
            classical
            exact irreducibleSupport (A t) (hA t) (coordPlusFormsFamily p Φ) k η ⊆ I₀ ∪ I t) →
          (by
            classical
            exact subsetDiam A hA (fun x (z : I₀) ↦ coordPlusFormsFamily p Φ z.1 x) ≤ η) →
          ∀ φ ∈ ⋃ ψ ∈ Φ, supportBall ψ r,
            ((2 : ℝ)⁻¹) ^ ((m + 1) * (p - 1)) - ν ≤
              subsetOverlap A hA (fun x ↦ φ (cubeVec p x)) := by
  obtain ⟨η₀, hη₀, hmain⟩ :=
    exists_eta_subsetOverlap_ge_of_irreducibleSupport_subset.{u} p hk hm hν
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη B r hB hBr ι _ Φ hΦ A hA I₀ I hd₀ hdI hirr hdiam φ hφ
  exact hmain hη hB hBr Φ hΦ.le A hA I₀ I hd₀ hdI hirr hdiam φ hφ

end OverlapCoreTheorem

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness -/

section Witness

private lemma subsetUniformPMF_map_coord_eq_uniform_of_flip {ι : Type*}
    [DecidableEq ι] (A : Finset (ι → Bool)) (hA : A.Nonempty) (j : ι)
    (hflip : ∀ x ∈ A, Function.update x j (!x j) ∈ A) :
    (subsetUniformPMF A hA).map (fun x ↦ x j) = PMF.uniformFintype Bool := by
  classical
  have hinv : ∀ x : ι → Bool,
      Function.update (Function.update x j (!x j)) j (!(Function.update x j (!x j) j)) = x := by
    intro x; ext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
  have hbij : #(A.filter fun x ↦ x j = false) = #(A.filter fun x ↦ x j = true) :=
    Finset.card_bij (fun x _ ↦ Function.update x j (!x j))
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨hflip x (Finset.mem_filter.mp hx).1, by simp [(Finset.mem_filter.mp hx).2]⟩)
      (fun x₁ _ x₂ _ heq ↦ by
        simpa only [hinv] using congrArg (fun y ↦ Function.update y j (!y j)) heq)
      fun y hy ↦ ⟨Function.update y j (!y j), Finset.mem_filter.mpr
        ⟨hflip y (Finset.mem_filter.mp hy).1, by simp [(Finset.mem_filter.mp hy).2]⟩, hinv y⟩
  have htot : #(A.filter fun x ↦ x j = false) + #(A.filter fun x ↦ x j = true) = #A := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; cases x j <;> simp
    · exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        Bool.false_ne_true ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  ext b; refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [subsetUniformPMF_map_apply_toReal, PMF.uniformFintype_apply, Fintype.card_bool,
    ENNReal.toReal_inv, show ((2 : ℕ) : ℝ≥0∞).toReal = 2 by norm_num]
  have hA_ne : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  cases b
  · have h2 : 2 * (#(A.filter fun x ↦ x j = false) : ℝ) = #A := by exact_mod_cast (by omega)
    field_simp [hA_ne]; linarith
  · have h2 : 2 * (#(A.filter fun x ↦ x j = true) : ℝ) = #A := by exact_mod_cast (by omega)
    field_simp [hA_ne]; linarith

private lemma notMem_irreducibleSupport_of_flip_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p k : ℕ} [NeZero p] {Φ : Finset ((ι → ZMod p) →ₗ[ZMod p] ZMod p)}
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (j : ι)
    (hflipA : ∀ x ∈ A, Function.update x j (!x j) ∈ A)
    (hflipΦ : ∀ ψ ∈ Φ, ∀ x : ι → Bool,
      ψ (cubeVec p (Function.update x j (!x j))) = ψ (cubeVec p x))
    {η : ℝ} (hη : 0 < η) :
    (Sum.inl j : ι ⊕ ↥Φ) ∉ irreducibleSupport A hA (coordPlusFormsFamily p Φ) k η := by
  classical
  let F := coordPlusFormsFamily p Φ
  have _ : ∀ z : ι ⊕ ↥Φ, DecidableEq (coordPlusExtCod ι (fun _ : ↥Φ ↦ ZMod p) z) :=
    fun _ ↦ Classical.decEq _
  have hflipF : ∀ z : ι ⊕ ↥Φ, z ≠ Sum.inl j → ∀ x : ι → Bool,
      F z (Function.update x j (!x j)) = F z x := by
    rintro (i | ⟨ψ, hψ⟩) hz x
    · exact congrArg ULift.up (Function.update_of_ne (fun h ↦ hz (congrArg Sum.inl h)) _ _)
    · exact hflipΦ ψ hψ x
  intro hmem; rcases mem_irreducibleSupport_iff.mp hmem with ⟨T, hT_mem, hjT⟩
  have hirr := (mem_irreducibleSubfamilies_iff.mp hT_mem).2; let S := T.erase (Sum.inl j)
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · have hT_eq : T = {Sum.inl j} := by
      ext z; simp only [Finset.mem_singleton]
      exact ⟨fun hz ↦ Classical.byContradiction fun hzj ↦
        Finset.notMem_empty z (hS0 ▸ Finset.mem_erase.mpr ⟨hzj, hz⟩), fun h ↦ h ▸ hjT⟩
    rw [hT_eq, isIrreducibleSubfamily_singleton_iff, subsetFamilyNegentropy_singleton] at hirr
    have hzero : subsetNegentropy A hA (F (Sum.inl j)) = 0 :=
      (subsetNegentropy_comp_equiv A hA (fun x ↦ x j) Equiv.ulift.symm).trans
        ((subsetNegentropy_eq_zero_iff A hA (fun x ↦ x j)).mpr
          (subsetUniformPMF_map_coord_eq_uniform_of_flip A hA j hflipA))
    linarith
  · have hdisj : Disjoint S {Sum.inl j} :=
      Finset.disjoint_singleton_right.mpr (Finset.notMem_erase _ _)
    have hunion : S ∪ {Sum.inl j} = T := by
      rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hjT]
    have hge := (eta_le_subsetFamilyCondNegentropy_of_union_irreducible hdisj hSne
      (Finset.singleton_nonempty _) (hunion ▸ hirr)).2
    have hcond0 : subsetFamilyCondNegentropy A hA F {Sum.inl j} S = 0 := by
      rw [subsetFamilyCondNegentropy_eq_sum_cond]
      refine Finset.sum_eq_zero fun y _ ↦ ?_; split_ifs with hy
      · have hflip_y : ∀ x ∈ A.filter (fun x ↦ (fun b : S ↦ F b.1 x) = y),
            Function.update x j (!x j) ∈ A.filter (fun x ↦ (fun b : S ↦ F b.1 x) = y) := by
          intro x hx; rw [Finset.mem_filter] at hx ⊢
          exact ⟨hflipA x hx.1, hx.2 ▸ funext fun ⟨b, hb⟩ ↦ hflipF b (Finset.ne_of_mem_erase hb) x⟩
        have hzero_y : subsetNegentropy (A.filter (fun x ↦ (fun b : S ↦ F b.1 x) = y)) hy
            (F (Sum.inl j)) = 0 :=
          (subsetNegentropy_comp_equiv _ hy (fun x ↦ x j) Equiv.ulift.symm).trans
            ((subsetNegentropy_eq_zero_iff _ hy (fun x ↦ x j)).mpr
              (subsetUniformPMF_map_coord_eq_uniform_of_flip _ hy j hflip_y))
        rw [(subsetFamilyNegentropy_singleton _ hy F (Sum.inl j)).trans hzero_y, mul_zero]
      · rfl
    linarith

/-- Concrete intended-domain non-vacuity witness for
`exists_eta_subsetOverlap_ge_of_irreducibleSupport_subset_card_eq` on `Fin 3 → Bool` over `ZMod 3`
(`p = 3`, `k = 2`, `m = 2`, `B = 1`, `r = 1`, `ν = 1 / 128`) with two distinct half-cubes
`A 0 ≠ A 1` of density `1 / 2`, `Φ = {coordForm 3 2}`, and
`φ = coordForm 3 0 + coordForm 3 2 ∈ supportBall ψ 1`. -/
theorem overlapCore_fin_three_zmod_three_witness :
    let A : Fin 2 → Finset (Fin 3 → Bool) :=
      ![Finset.univ.filter (fun x ↦ x 0 = false), Finset.univ.filter (fun x ↦ x 1 = false)]
    have hA : ∀ t, (A t).Nonempty := fun t ↦ by
      fin_cases t <;> exact ⟨fun _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let Φ : Finset ((Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3) := {coordForm 3 2}
    let φ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := coordForm 3 0 + coordForm 3 2
    A 0 ≠ A 1 ∧ (∀ t, subsetDensity (A t) = 1 / 2) ∧ #Φ = 1 ∧ φ ∈ ⋃ ψ ∈ Φ, supportBall ψ 1 ∧
      (1 / 128 : ℝ) ≤ subsetOverlap A hA (fun x ↦ φ (cubeVec 3 x)) := by
  dsimp only; have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let half (i : Fin 3) : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ x i = false
  have hhalf_flip : ∀ (i j : Fin 3), i ≠ j →
      ∀ x ∈ half i, Function.update x j (!x j) ∈ half i := fun i j hij x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Function.update_of_ne hij]; exact (Finset.mem_filter.mp hx).2⟩
  let A : Fin 2 → Finset (Fin 3 → Bool) := ![half 0, half 1]
  have hA : ∀ t, (A t).Nonempty := fun t ↦ by
    fin_cases t <;> exact ⟨fun _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let Φ : Finset ((Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3) := {coordForm 3 2}
  let φ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := coordForm 3 0 + coordForm 3 2
  have hA_ne : A 0 ≠ A 1 := fun h ↦ by
    have h01 : half 0 = half 1 := h
    have hx : (fun i : Fin 3 ↦ decide (i = 0)) ∈ half 1 := by simp [half]
    rw [← h01] at hx; simp [half] at hx
  have hc0 : #(half 0) = 4 := by decide
  have hc1 : #(half 1) = 4 := by decide
  have hdens : ∀ t, subsetDensity (A t) = 1 / 2 := fun t ↦ by
    fin_cases t
    · change subsetDensity (half 0) = 1 / 2; rw [subsetDensity_def, hc0, Fintype.card_fin]; norm_num
    · change subsetDensity (half 1) = 1 / 2; rw [subsetDensity_def, hc1, Fintype.card_fin]; norm_num
  have hΦ_card : #Φ = 1 := Finset.card_singleton _
  have hφ_ball : φ ∈ ⋃ ψ ∈ Φ, supportBall ψ 1 :=
    Set.mem_iUnion₂.mpr ⟨coordForm 3 2, Finset.mem_singleton_self _, by
      rw [mem_supportBall_iff, supportDist_comm, supportDist_def,
        show φ - coordForm 3 2 = coordForm 3 0 from add_sub_cancel_right _ _,
        linearFormSupport_coordForm, Finset.card_singleton]⟩
  obtain ⟨η₀, hη₀, hcore⟩ :=
    exists_eta_subsetOverlap_ge_of_irreducibleSupport_subset_card_eq.{0} 3
      (k := 2) (m := 2) (ν := 1 / 128) (by omega) (by omega) (by norm_num)
  let η : ℝ := η₀ / 2; have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hη_mem : η ∈ Set.Ioo 0 η₀ := ⟨hη_pos, by dsimp only [η]; linarith⟩
  classical
  let ψ_sub : ↥Φ := ⟨coordForm 3 2, Finset.mem_singleton_self _⟩
  let I : Fin 2 → Finset (Fin 3 ⊕ ↥Φ) := ![{Sum.inl 0}, {Sum.inl 1}]
  let I₀ : Finset (Fin 3 ⊕ ↥Φ) := {Sum.inl 2, Sum.inr ψ_sub}
  have hd₀ : ∀ t, Disjoint I₀ (I t) := fun t ↦ by fin_cases t <;> simp [I₀, I]
  have hdI : Pairwise fun t₁ t₂ ↦ Disjoint (I t₁) (I t₂) := by
    intro t₁ t₂ hne; fin_cases t₁ <;> fin_cases t₂ <;> simp_all [I]
  have huniv_cov : ∀ z : Fin 3 ⊕ ↥Φ, z = Sum.inl 0 ∨ z = Sum.inl 1 ∨ z ∈ I₀ := by
    rintro (i | ⟨ψ, hψ⟩)
    · fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
        exact Or.inr (Or.inr (by simp [I₀]))]
    · rw [show (⟨ψ, hψ⟩ : ↥Φ) = ψ_sub from Subtype.ext (Finset.mem_singleton.mp hψ)]
      exact Or.inr (Or.inr (by simp [I₀]))
  have hflipΦ : ∀ j : Fin 3, j ≠ 2 → ∀ ψ ∈ Φ, ∀ x : Fin 3 → Bool,
      ψ (cubeVec 3 (Function.update x j (!x j))) = ψ (cubeVec 3 x) := fun j hj ψ hψ x ↦ by
    rw [Finset.mem_singleton.mp hψ, coordForm_cubeVec, coordForm_cubeVec,
      Function.update_of_ne hj.symm]
  have hirr : ∀ t,
      irreducibleSupport (A t) (hA t) (coordPlusFormsFamily 3 Φ) 2 η ⊆ I₀ ∪ I t := fun t ↦ by
    fin_cases t
    · have hnot := notMem_irreducibleSupport_of_flip_invariant (k := 2) (half 0) (hA 0) 1
        (hhalf_flip 0 1 (by omega)) (hflipΦ 1 (by omega)) hη_pos
      intro z hz; rcases huniv_cov z with rfl | rfl | hz0
      · exact Finset.mem_union_right _ (by simp [I])
      · exact absurd hz hnot
      · exact Finset.mem_union_left _ hz0
    · have hnot := notMem_irreducibleSupport_of_flip_invariant (k := 2) (half 1) (hA 1) 0
        (hhalf_flip 1 0 (by omega)) (hflipΦ 0 (by omega)) hη_pos
      intro z hz; rcases huniv_cov z with rfl | rfl | hz0
      · exact absurd hz hnot
      · exact Finset.mem_union_right _ (by simp [I])
      · exact Finset.mem_union_left _ hz0
  have hdiam0 : subsetDiam A hA (fun x (z : I₀) ↦ coordPlusFormsFamily 3 Φ z.1 x) ≤ η := by
    let lift2 : Bool → ∀ z : I₀, coordPlusExtCod (Fin 3) (fun _ : ↥Φ ↦ ZMod 3) z.1 :=
      fun b ⟨z, _⟩ ↦ match z with | Sum.inl _ => ULift.up b | Sum.inr _ => boolToZMod 3 b
    have hfactor : (fun x (z : I₀) ↦ coordPlusFormsFamily 3 Φ z.1 x) =
        lift2 ∘ (fun x : Fin 3 → Bool ↦ x 2) := by
      funext x; ext ⟨z, hz⟩; rcases z with i | ⟨ψ, hψ⟩
      · have hi2 : i = 2 := by simpa [I₀] using hz
        subst hi2; rfl
      · have hψ' := Finset.mem_singleton.mp hψ; subst hψ'; rfl
    rw [hfactor]; refine (subsetDiam_comp_le A hA (fun x ↦ x 2) lift2).trans ?_
    rw [subsetDiam_le_iff hη_pos.le]; intro i j
    have hunif_coord : ∀ t : Fin 2,
        subsetPushPMF (A t) (hA t) (fun x ↦ x 2) = PMF.uniformFintype Bool := fun t ↦ by
      rw [subsetPushPMF_def]; fin_cases t
      · exact subsetUniformPMF_map_coord_eq_uniform_of_flip (half 0) (hA 0) 2
          (hhalf_flip 0 2 (by omega))
      · exact subsetUniformPMF_map_coord_eq_uniform_of_flip (half 1) (hA 1) 2
          (hhalf_flip 1 2 (by omega))
    rw [subsetTV_def, hunif_coord i, hunif_coord j, pmfTV_self]; exact hη_pos.le
  have hoverlap := hcore hη_mem (B := 1) (r := 1) (by omega) (by omega) Φ hΦ_card A hA I₀ I
    hd₀ hdI (fun t ↦ by convert hirr t) (by convert hdiam0) φ hφ_ball
  refine ⟨hA_ne, hdens, hΦ_card, hφ_ball, ?_⟩
  linarith [show ((2 : ℝ)⁻¹) ^ ((2 + 1) * (3 - 1)) - 1 / 128 = 1 / 128 by norm_num]

end Witness

end Papers.arxiv_2309_14229
