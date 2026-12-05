module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Giannelli, Giada Volpato, "Sylow
   branching coefficients and hook partitions", arXiv:2301.07580v1,
   https://arxiv.org/abs/2301.07580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07580.NonlinearInclusion

/-!
# Hook-Degree Box Structure and Thresholds (Theorems 5.10 and 5.11)

This module formalizes Theorems 5.10 and 5.11 from Section 5 of Eugenio Giannelli and Giada
Volpato, *Sylow branching coefficients and hook partitions* (`arXiv:2301.07580v1`) under standard
Lean axioms:

1. **Constituent-multiplicity lifting lemmas**:
   `three_le_natCard_sylowTwoPow_of_ne_deg` and `three_le_natCard_sylowTwoPow_of_two_three` lift
   constituent counts from `sylowTwoPow m` to `sylowTwoPow (m + 1)` via induced wreath characters.
2. **Theorem 5.10 (`thm: 2_power`, `main.tex:545–642`)**: `hookThresholdTwoPow` ($t_n^k$),
   `exists_hookBox_twoPow`, and the uniqueness/recurrence characterizations showing
   $\mathcal{H}_{2^n}^k = \bar{\mathcal{B}}_{2^n}(t_n^k)$ with $t_n^k \in [2^{n-1} + 1, 2^n]$ and
   at least three distinct degree-$2^k$ irreducible constituents for every
   $\lambda \in \bar{\mathcal{B}}_{2^n}(t_n^k - 1)$ when $k > 1$.
3. **Theorem 5.11 (`thm: generic_case`, `main.tex:644–676`)**: `hookThreshold` ($T_n^k$),
   `exists_hookBox_generic`, and `hookThreshold_eq_twoPow`, showing
   $\mathcal{H}_n^k = \bar{\mathcal{B}}_n(T_n^k)$ with $T_n^k \in [1, n]$ and at least three
   distinct degree-$2^k$ irreducible constituents for every
   $\lambda \in \bar{\mathcal{B}}_n(T_n^k - 1)$ when $k > 1$.

## Source correspondence & errata

Source: `main.tex` (`arXiv:2301.07580v1`), Section 5,
lines 545–676. Minor proof-step gaps in the source (treating $n = 3$ as an explicit base case
for $k = 2$ in Theorem 5.10, ensuring distinct unordered pairs in Case 2 of Theorem 5.10,
maintaining $t_m^h \ge 2^{m-1} + 2$ for $m \ge 3$ so Lemma 5.7 applies to $t_m^h - 1$, and
proving that a maximizing tuple in Theorem 5.11(2) has some entry $j_i \ge 2$) are resolved
rigorously and documented in `README.md#formalization-notes`.
-/

public section

open Finset
open TauCeti (spechtModuleℂ littlewoodRichardsonCoeff irreducibleCharacters irreducibleConstituents)
open Nat.Partition (hookPartition)
open scoped BigOperators

namespace Papers.arxiv_2301_07580

/-! ### Section 1: Combinatorial & Wreath Constituent-Count Helpers -/

private theorem two_pow_succ_eq_add' (n : ℕ) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  rw [pow_succ, mul_two]

private theorem eq_of_two_pow_cast_eq {a b : ℕ} (h : (2 ^ a : ℂ) = (2 ^ b : ℂ)) : a = b :=
  Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.cast_injective (R := ℂ) (by simpa using h))

private theorem mem_sylowConstituents_twoPow_iff' {n k : ℕ}
    [hP : Fintype (sylowTwoPowSubgroup n)] {lam : (2 ^ n).Partition}
    {φ : sylowTwoPowSubgroup n → ℂ} :
    φ ∈ sylowConstituentsOfTwoPowDeg (sylowTwoPow n) lam k ↔
      φ ∈ irreducibleConstituents ℂ
        ((sylowTwoPowSubgroup n).resFDRep (spechtModuleℂ lam)).character ∧ φ 1 = (2 ^ k : ℂ) := by
  cases Subsingleton.elim (Fintype.ofFinite (sylowTwoPow n).toSubgroup) hP; rfl

private theorem equivCast_hookPartition {m n x : ℕ} (h : m = n) :
    Equiv.cast (congrArg Nat.Partition h) (hookPartition m x) = hookPartition n x := by
  subst h; rfl

private theorem rowLen_ofPartition_cast {a b : ℕ} (h : a = b) (lam : a.Partition) (i : ℕ) :
    (YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition h) lam)).rowLen i =
      (YoungDiagram.ofPartition lam).rowLen i := by
  subst h; rfl

private theorem ncard_sdiff_singleton_eq {α : Type*} {S : Set α} {x : α} (hx : x ∈ S)
    (hS : S.Finite) : (S \ {x}).ncard + 1 = S.ncard := by
  have hins : insert x (S \ {x}) = S := by
    ext y; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun h ↦ h ▸ hx) And.left,
      fun hy ↦ by by_cases hxy : y = x <;> simp [hxy, hy]⟩
  have h1 := Set.ncard_insert_of_notMem (a := x) (s := S \ {x}) (by simp) hS.sdiff
  rw [hins] at h1; exact h1.symm

private theorem two_le_natCard_iff {α : Type*} {S : Set α} (hS : S.Finite) :
    2 ≤ Nat.card S ↔ ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂ := by
  rw [Nat.card_coe_set_eq]
  constructor
  · intro h
    obtain ⟨x₁, hx₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
    have h1 := ncard_sdiff_singleton_eq hx₁ hS
    obtain ⟨x₂, hx₂S, hx₂ne⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S \ {x₁}).ncard ≠ 0)
    exact ⟨x₁, hx₁, x₂, hx₂S, fun h ↦ hx₂ne (by simpa using h.symm)⟩
  · rintro ⟨x₁, hx₁, x₂, hx₂, hne⟩
    have hsub : ({x₁, x₂} : Set α) ⊆ S := Set.insert_subset hx₁ (Set.singleton_subset_iff.mpr hx₂)
    calc 2 = ({x₁, x₂} : Set α).ncard := by
          rw [Set.ncard_insert_of_notMem (by simp [hne]), Set.ncard_singleton]
      _ ≤ S.ncard := Set.ncard_le_ncard hsub hS

private theorem three_le_natCard_iff {α : Type*} {S : Set α} (hS : S.Finite) :
    3 ≤ Nat.card S ↔ ∃ x₁ ∈ S, ∃ x₂ ∈ S, ∃ x₃ ∈ S, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  rw [Nat.card_coe_set_eq]
  constructor
  · intro h
    obtain ⟨x₁, hx₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
    have hS1 := ncard_sdiff_singleton_eq hx₁ hS
    obtain ⟨x₂, hx₂S, hx₂ne1⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S \ {x₁}).ncard ≠ 0)
    have hx₂mem : x₂ ∈ S \ {x₁} := ⟨hx₂S, hx₂ne1⟩
    have hS2 := ncard_sdiff_singleton_eq hx₂mem hS.sdiff
    obtain ⟨x₃, ⟨hx₃S, hx₃ne1⟩, hx₃ne2⟩ :=
      Set.nonempty_of_ncard_ne_zero (by omega : ((S \ {x₁}) \ {x₂}).ncard ≠ 0)
    exact ⟨x₁, hx₁, x₂, hx₂S, x₃, hx₃S,
      fun h ↦ hx₂ne1 (by simpa using h.symm),
      fun h ↦ hx₃ne1 (by simpa using h.symm),
      fun h ↦ hx₃ne2 (by simpa using h.symm)⟩
  · rintro ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩
    have hsub : ({x₁, x₂, x₃} : Set α) ⊆ S :=
      Set.insert_subset hx₁ (Set.insert_subset hx₂ (Set.singleton_subset_iff.mpr hx₃))
    calc 3 = ({x₁, x₂, x₃} : Set α).ncard := by
          rw [Set.ncard_insert_of_notMem (by simp [h12, h13]),
            Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]
      _ ≤ S.ncard := Set.ncard_le_ncard hsub hS

private theorem groupChar_of_sylowConstituent {m k : ℕ} [Fintype (sylowTwoPowSubgroup m)]
    {μ : (2 ^ m).Partition} {φsub : sylowTwoPowSubgroup m → ℂ}
    (h : φsub ∈ sylowConstituentsOfTwoPowDeg (sylowTwoPow m) μ k) :
    let φ := φsub ∘ sylowTwoPowMulEquiv m
    φ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m) ∧
      (φ ∘ (sylowTwoPowMulEquiv m).symm) ∈ irreducibleConstituents ℂ
        ((sylowTwoPowSubgroup m).resFDRep (spechtModuleℂ μ)).character ∧
      φ 1 = (2 ^ k : ℂ) := by
  obtain ⟨hc, hd⟩ := mem_sylowConstituents_twoPow_iff'.mp h
  refine ⟨comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv m)
    (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hc), ?_, by simpa using hd⟩
  rwa [show (φsub ∘ sylowTwoPowMulEquiv m) ∘ (sylowTwoPowMulEquiv m).symm = φsub from
    funext fun y ↦ congrArg φsub ((sylowTwoPowMulEquiv m).apply_symm_apply y)]

private theorem wreathIndChar_mem_sylowConstituents_twoPow {m i j : ℕ}
    [Fintype (sylowTwoPowSubgroup m)]
    {lam : (2 ^ (m + 1)).Partition} {μ₁ μ₂ : (2 ^ m).Partition}
    (hlr : littlewoodRichardsonCoeff μ₁ μ₂
      (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add' m)) lam) ≠ 0)
    {φ₁ φ₂ : sylowTwoPowGroup m → ℂ}
    (hφ₁ : φ₁ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m))
    (hφ₂ : φ₂ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m)) (hne : φ₁ ≠ φ₂)
    (hc₁ : (φ₁ ∘ (sylowTwoPowMulEquiv m).symm) ∈ irreducibleConstituents ℂ
      ((sylowTwoPowSubgroup m).resFDRep (spechtModuleℂ μ₁)).character)
    (hc₂ : (φ₂ ∘ (sylowTwoPowMulEquiv m).symm) ∈ irreducibleConstituents ℂ
      ((sylowTwoPowSubgroup m).resFDRep (spechtModuleℂ μ₂)).character)
    (hd₁ : φ₁ 1 = (2 ^ i : ℂ)) (hd₂ : φ₂ 1 = (2 ^ j : ℂ)) :
    (wreathIndChar (G := sylowTwoPowGroup m) φ₁ φ₂ ∘ (sylowTwoPowMulEquiv (m + 1)).symm) ∈
      sylowConstituentsOfTwoPowDeg (sylowTwoPow (m + 1)) lam (i + j + 1) := by
  let _ : Fintype (sylowTwoPowSubgroup (m + 1)) := Fintype.ofFinite _
  rw [mem_sylowConstituents_twoPow_iff']
  refine ⟨(wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_iff lam hφ₁ hφ₂ hne).mpr
    ⟨μ₁, μ₂, hlr, hc₁, hc₂⟩, ?_⟩
  change wreathIndChar (G := sylowTwoPowGroup m) φ₁ φ₂ ((sylowTwoPowMulEquiv (m + 1)).symm 1) =
    (2 ^ (i + j + 1) : ℂ)
  rw [map_one, wreathIndChar_twoPow_apply_one (n := m) rfl, hd₁, hd₂, pow_succ, pow_add]; ring

private theorem comp_sylowTwoPowMulEquiv_symm_inj {n : ℕ} {f g : sylowTwoPowGroup n → ℂ}
    (h : f ∘ (sylowTwoPowMulEquiv n).symm = g ∘ (sylowTwoPowMulEquiv n).symm) : f = g :=
  funext fun w ↦ by
    have hv := congrFun h (sylowTwoPowMulEquiv n w)
    simpa [Function.comp_apply] using hv

private theorem comp_sylowTwoPowMulEquiv_ne {n : ℕ} {a b : sylowTwoPowSubgroup n → ℂ}
    (h : a ≠ b) : (a ∘ sylowTwoPowMulEquiv n) ≠ (b ∘ sylowTwoPowMulEquiv n) := fun heq ↦
  h (funext fun z ↦ by
    have hv := congrFun heq ((sylowTwoPowMulEquiv n).symm z)
    simpa only [Function.comp_apply, MulEquiv.apply_symm_apply] using hv)

/-- Lifting three distinct constituents when the two base factors have different degrees
($i \ne j$): if $\mu_1$ has at least $3$ constituents of degree $2^i$ and $\mu_2$ has at least
$1$ constituent of degree $2^j$, then $\lambda$ has at least $3$ constituents of degree
$2^{i+j+1}$. -/
theorem three_le_natCard_sylowTwoPow_of_ne_deg {m i j : ℕ} (hij : i ≠ j)
    {lam : (2 ^ (m + 1)).Partition} {μ₁ μ₂ : (2 ^ m).Partition}
    (hlr : littlewoodRichardsonCoeff μ₁ μ₂
      (Equiv.cast (congrArg Nat.Partition (by rw [pow_succ, mul_two])) lam) ≠ 0)
    (hμ₁ : 3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow m) μ₁ i))
    (hμ₂ : 1 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow m) μ₂ j)) :
    3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (m + 1)) lam (i + j + 1)) := by
  let _ : Fintype (sylowTwoPowSubgroup m) := Fintype.ofFinite _
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h12, h13, h23⟩ :=
    (three_le_natCard_iff (finite_sylowConstituentsOfTwoPowDeg _ _ _)).mp hμ₁
  have hne₂ : (sylowConstituentsOfTwoPowDeg (sylowTwoPow m) μ₂ j).Nonempty := by
    rw [Nat.card_coe_set_eq] at hμ₂
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨b, hb⟩ := hne₂
  obtain ⟨hφ₁, hc₁, hd₁⟩ := groupChar_of_sylowConstituent ha₁
  obtain ⟨hφ₂, hc₂, hd₂⟩ := groupChar_of_sylowConstituent ha₂
  obtain ⟨hφ₃, hc₃, hd₃⟩ := groupChar_of_sylowConstituent ha₃
  obtain ⟨hψ, hcψ, hdψ⟩ := groupChar_of_sylowConstituent hb
  set φ₁ := a₁ ∘ sylowTwoPowMulEquiv m
  set φ₂ := a₂ ∘ sylowTwoPowMulEquiv m
  set φ₃ := a₃ ∘ sylowTwoPowMulEquiv m
  set ψ := b ∘ sylowTwoPowMulEquiv m
  have hne_deg : ∀ {φ : sylowTwoPowGroup m → ℂ}, φ 1 = (2 ^ i : ℂ) → φ ≠ ψ := fun hd h ↦
    hij (eq_of_two_pow_cast_eq (hd.symm.trans ((congrFun h 1).trans hdψ)))
  have hpair_ne : ∀ {x y : sylowTwoPowGroup m → ℂ},
      x ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m) →
      y ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m) →
      x 1 = (2 ^ i : ℂ) → y 1 = (2 ^ i : ℂ) → x ≠ y →
      wreathIndChar (G := sylowTwoPowGroup m) x ψ ∘ (sylowTwoPowMulEquiv (m + 1)).symm ≠
        wreathIndChar (G := sylowTwoPowGroup m) y ψ ∘ (sylowTwoPowMulEquiv (m + 1)).symm := by
    intro x y hx hy hdx hdy hxy heq
    rcases (wreathIndChar_eq_iff hx hψ hy hψ).mp (comp_sylowTwoPowMulEquiv_symm_inj heq) with
      ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxy h1
    · exact hne_deg hdx h1
  refine (three_le_natCard_iff (finite_sylowConstituentsOfTwoPowDeg _ _ _)).mpr
    ⟨_, wreathIndChar_mem_sylowConstituents_twoPow hlr hφ₁ hψ (hne_deg hd₁) hc₁ hcψ hd₁ hdψ,
     _, wreathIndChar_mem_sylowConstituents_twoPow hlr hφ₂ hψ (hne_deg hd₂) hc₂ hcψ hd₂ hdψ,
     _, wreathIndChar_mem_sylowConstituents_twoPow hlr hφ₃ hψ (hne_deg hd₃) hc₃ hcψ hd₃ hdψ,
     hpair_ne hφ₁ hφ₂ hd₁ hd₂ (comp_sylowTwoPowMulEquiv_ne h12),
     hpair_ne hφ₁ hφ₃ hd₁ hd₃ (comp_sylowTwoPowMulEquiv_ne h13),
     hpair_ne hφ₂ hφ₃ hd₂ hd₃ (comp_sylowTwoPowMulEquiv_ne h23)⟩

private theorem exists_three_pairs_of_two_three {α : Type*}
    {φ₁ φ₂ ψ₁ ψ₂ ψ₃ : α} (hφ12 : φ₁ ≠ φ₂) (hψ12 : ψ₁ ≠ ψ₂) (hψ13 : ψ₁ ≠ ψ₃) (hψ23 : ψ₂ ≠ ψ₃) :
    ∃ u₁ v₁ u₂ v₂ u₃ v₃ : α,
      (u₁ = φ₁ ∨ u₁ = φ₂) ∧ (u₂ = φ₁ ∨ u₂ = φ₂) ∧ (u₃ = φ₁ ∨ u₃ = φ₂) ∧
      (v₁ = ψ₁ ∨ v₁ = ψ₂ ∨ v₁ = ψ₃) ∧ (v₂ = ψ₁ ∨ v₂ = ψ₂ ∨ v₂ = ψ₃) ∧
      (v₃ = ψ₁ ∨ v₃ = ψ₂ ∨ v₃ = ψ₃) ∧
      u₁ ≠ v₁ ∧ u₂ ≠ v₂ ∧ u₃ ≠ v₃ ∧
      ¬((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)) ∧
      ¬((u₁ = u₃ ∧ v₁ = v₃) ∨ (u₁ = v₃ ∧ v₁ = u₃)) ∧
      ¬((u₂ = u₃ ∧ v₂ = v₃) ∨ (u₂ = v₃ ∧ v₂ = u₃)) := by
  by_cases h1 : φ₁ ≠ ψ₁ ∧ φ₁ ≠ ψ₂ ∧ φ₁ ≠ ψ₃
  · exact ⟨φ₁, ψ₁, φ₁, ψ₂, φ₁, ψ₃, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto,
      h1.1, h1.2.1, h1.2.2, by tauto, by tauto, by tauto⟩
  · by_cases h2 : φ₂ ≠ ψ₁ ∧ φ₂ ≠ ψ₂ ∧ φ₂ ≠ ψ₃
    · exact ⟨φ₂, ψ₁, φ₂, ψ₂, φ₂, ψ₃, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto,
        h2.1, h2.2.1, h2.2.2, by tauto, by tauto, by tauto⟩
    · have h1' : φ₁ = ψ₁ ∨ φ₁ = ψ₂ ∨ φ₁ = ψ₃ := by tauto
      have h2' : φ₂ = ψ₁ ∨ φ₂ = ψ₂ ∨ φ₂ = ψ₃ := by tauto
      rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
      · exact absurd rfl hφ12
      · exact ⟨φ₁, φ₂, φ₁, ψ₃, φ₂, ψ₃, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto,
          hφ12, hψ13, hψ23, by tauto, by tauto, by tauto⟩
      · exact ⟨φ₁, ψ₂, φ₁, φ₂, φ₂, ψ₂, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto,
          hψ12, hφ12, hψ23.symm, by tauto, by tauto, by tauto⟩
      · exact ⟨φ₁, φ₂, φ₁, ψ₃, φ₂, ψ₃, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto,
          hφ12, hψ23, hψ13, by tauto, by tauto, by tauto⟩
      · exact absurd rfl hφ12
      · exact ⟨φ₁, ψ₁, φ₁, φ₂, φ₂, ψ₁, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto,
          hψ12.symm, hφ12, hψ13.symm, by tauto, by tauto, by tauto⟩
      · exact ⟨φ₁, ψ₂, φ₁, φ₂, φ₂, ψ₂, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto,
          hψ23.symm, hφ12, hψ12, by tauto, by tauto, by tauto⟩
      · exact ⟨φ₁, ψ₁, φ₁, φ₂, φ₂, ψ₁, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto,
          hψ13.symm, hφ12, hψ12.symm, by tauto, by tauto, by tauto⟩
      · exact absurd rfl hφ12

/-- Lifting three distinct constituents when both base factors have the same degree $2^w$: if
$\mu_1$ has at least $2$ constituents of degree $2^w$ and $\mu_2$ has at least $3$ constituents
of degree $2^w$, then $\lambda$ has at least $3$ distinct constituents of degree $2^{2w+1}$. -/
theorem three_le_natCard_sylowTwoPow_of_two_three {m w : ℕ}
    {lam : (2 ^ (m + 1)).Partition} {μ₁ μ₂ : (2 ^ m).Partition}
    (hlr : littlewoodRichardsonCoeff μ₁ μ₂
      (Equiv.cast (congrArg Nat.Partition (by rw [pow_succ, mul_two])) lam) ≠ 0)
    (hμ₁ : 2 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow m) μ₁ w))
    (hμ₂ : 3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow m) μ₂ w)) :
    3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (m + 1)) lam (w + w + 1)) := by
  let _ : Fintype (sylowTwoPowSubgroup m) := Fintype.ofFinite _
  obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ :=
    (two_le_natCard_iff (finite_sylowConstituentsOfTwoPowDeg _ _ _)).mp hμ₁
  obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, hb12, hb13, hb23⟩ :=
    (three_le_natCard_iff (finite_sylowConstituentsOfTwoPowDeg _ _ _)).mp hμ₂
  obtain ⟨hφ₁, hcφ₁, hdφ₁⟩ := groupChar_of_sylowConstituent ha₁
  obtain ⟨hφ₂, hcφ₂, hdφ₂⟩ := groupChar_of_sylowConstituent ha₂
  obtain ⟨hψ₁, hcψ₁, hdψ₁⟩ := groupChar_of_sylowConstituent hb₁
  obtain ⟨hψ₂, hcψ₂, hdψ₂⟩ := groupChar_of_sylowConstituent hb₂
  obtain ⟨hψ₃, hcψ₃, hdψ₃⟩ := groupChar_of_sylowConstituent hb₃
  obtain ⟨u₁, v₁, u₂, v₂, u₃, v₃, hu₁, hu₂, hu₃, hv₁, hv₂, hv₃, hne1, hne2, hne3,
    hp12, hp13, hp23⟩ := exists_three_pairs_of_two_three
      (comp_sylowTwoPowMulEquiv_ne ha12) (comp_sylowTwoPowMulEquiv_ne hb12)
      (comp_sylowTwoPowMulEquiv_ne hb13) (comp_sylowTwoPowMulEquiv_ne hb23)
  have hmem : ∀ {u v : sylowTwoPowGroup m → ℂ},
      (u = a₁ ∘ sylowTwoPowMulEquiv m ∨ u = a₂ ∘ sylowTwoPowMulEquiv m) →
      (v = b₁ ∘ sylowTwoPowMulEquiv m ∨ v = b₂ ∘ sylowTwoPowMulEquiv m ∨
        v = b₃ ∘ sylowTwoPowMulEquiv m) → u ≠ v →
      (wreathIndChar (G := sylowTwoPowGroup m) u v ∘ (sylowTwoPowMulEquiv (m + 1)).symm) ∈
        sylowConstituentsOfTwoPowDeg (sylowTwoPow (m + 1)) lam (w + w + 1) := by
    intro u v hu hv hne
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      exact wreathIndChar_mem_sylowConstituents_twoPow hlr ‹_› ‹_› hne ‹_› ‹_› ‹_› ‹_›
  have hirrU : ∀ {u}, (u = a₁ ∘ sylowTwoPowMulEquiv m ∨ u = a₂ ∘ sylowTwoPowMulEquiv m) →
      u ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m) :=
    fun h ↦ h.elim (fun h ↦ h ▸ hφ₁) (fun h ↦ h ▸ hφ₂)
  have hirrV : ∀ {v}, (v = b₁ ∘ sylowTwoPowMulEquiv m ∨ v = b₂ ∘ sylowTwoPowMulEquiv m ∨
      v = b₃ ∘ sylowTwoPowMulEquiv m) → v ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m) :=
    fun h ↦ h.elim (fun h ↦ h ▸ hψ₁) fun h ↦ h.elim (fun h ↦ h ▸ hψ₂) (fun h ↦ h ▸ hψ₃)
  refine (three_le_natCard_iff (finite_sylowConstituentsOfTwoPowDeg _ _ _)).mpr
    ⟨_, hmem hu₁ hv₁ hne1, _, hmem hu₂ hv₂ hne2, _, hmem hu₃ hv₃ hne3,
     fun heq ↦ hp12 ((wreathIndChar_eq_iff (hirrU hu₁) (hirrV hv₁)
       (hirrU hu₂) (hirrV hv₂)).mp (comp_sylowTwoPowMulEquiv_symm_inj heq)),
     fun heq ↦ hp13 ((wreathIndChar_eq_iff (hirrU hu₁) (hirrV hv₁)
       (hirrU hu₃) (hirrV hv₃)).mp (comp_sylowTwoPowMulEquiv_symm_inj heq)),
     fun heq ↦ hp23 ((wreathIndChar_eq_iff (hirrU hu₂) (hirrV hv₂)
       (hirrU hu₃) (hirrV hv₃)).mp (comp_sylowTwoPowMulEquiv_symm_inj heq))⟩

private theorem three_le_natCard_sylowTwoPow_k2 {m : ℕ} (hm : 3 ≤ m)
    {lam : (2 ^ (m + 1)).Partition} (hlam : lam ∈ hookBox (2 ^ (m + 1)) (2 ^ (m + 1) - 2)) :
    3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (m + 1)) lam 2) := by
  have h8 : 8 ≤ 2 ^ m := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hm)
  have h16 : 16 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
  obtain ⟨x, hx, rfl⟩ :=
    (mem_hookPartitions_iff_exists_hookPartition Nat.one_le_two_pow).mp (mem_hookBox_iff.mp hlam).2
  have hxb : 2 ≤ x ∧ x ≤ 2 ^ (m + 1) - 3 := by
    have hb := (hookPartition_mem_hookBox_iff hx).mp hlam; omega
  have hcase_ge3 : ∀ {y : ℕ}, y < 2 ^ (m + 1) → 3 ≤ y → y ≤ 2 ^ (m + 1) - 4 →
      3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (m + 1))
        (hookPartition (2 ^ (m + 1)) y) 2) := by
    intro y hy hy3 hy4
    have hmem : Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add' m))
        (hookPartition (2 ^ (m + 1)) y) ∈
        hookDiamond (hookBox (2 ^ m) (2 ^ m - 3)) (hookBox (2 ^ m) (2 ^ m)) := by
      rw [hookBox_hookDiamond_eq_nat (by omega) (by omega) (by omega) le_rfl,
        cast_mem_hookBox_iff (two_pow_succ_eq_add' m), hookPartition_mem_hookBox_iff hy]
      omega
    obtain ⟨⟨μ, hμ, ν, hν, hlr⟩, _⟩ := mem_hookDiamond_iff.mp hmem
    obtain ⟨u, hu, rfl⟩ :=
      (mem_hookPartitions_iff_exists_hookPartition Nat.one_le_two_pow).mp (mem_hookBox_iff.mp hμ).2
    have hub : 3 ≤ u ∧ u ≤ 2 ^ m - 4 := by
      have := (hookPartition_mem_hookBox_iff hu).mp hμ; omega
    have hμ3 : 3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow m)
        (hookPartition (2 ^ m) u) 1) := by
      rw [← degTwoConstituentCount_def, degTwoConstituentCount_eq_min (by omega) _ hu]; omega
    have hν1 : 1 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow m) ν 0) := by
      rw [← hookDegreeSet_zero Nat.one_le_two_pow (sylowTwoPow m)] at hν
      have := (mem_hookDegreeSet_iff_natCard_pos (sylowTwoPow m)).mp hν; omega
    exact three_le_natCard_sylowTwoPow_of_ne_deg (i := 1) (j := 0) (by decide) hlr.ne' hμ3 hν1
  have hcase_two : 3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (m + 1))
      (hookPartition (2 ^ (m + 1)) 2) 2) := by
    let _ : Fintype (sylowTwoPowSubgroup m) := Fintype.ofFinite _
    let _ : Fintype (sylowTwoPowSubgroup (m + 1)) := Fintype.ofFinite _
    have hlr11 : littlewoodRichardsonCoeff (hookPartition (2 ^ m) 1) (hookPartition (2 ^ m) 1)
        (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add' m))
          (hookPartition (2 ^ (m + 1)) 2)) ≠ 0 := by
      rw [equivCast_hookPartition (two_pow_succ_eq_add' m),
        littlewoodRichardsonCoeff_hookPartition (by omega) (by omega) (by omega)]
      simp
    have hlr20 : littlewoodRichardsonCoeff (hookPartition (2 ^ m) 2) (hookPartition (2 ^ m) 0)
        (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add' m))
          (hookPartition (2 ^ (m + 1)) 2)) ≠ 0 := by
      rw [equivCast_hookPartition (two_pow_succ_eq_add' m),
        littlewoodRichardsonCoeff_hookPartition (by omega) (by omega) (by omega)]
      simp
    have hθ_mem : hookOneConstituent m ⟨1, by omega⟩ ∈
        sylowConstituentsOfTwoPowDeg (sylowTwoPow m) (hookPartition (2 ^ m) 1) 1 := by
      rw [mem_sylowConstituents_twoPow_iff']
      refine ⟨(branchingCoeff_ne_zero_iff (sylowTwoPowSubgroup m) _ _).mp ?_, ?_⟩
      · rw [branchingCoeff_sylowTwoPow_hookOne (by omega)
          (hookOneConstituent_mem_irreducibleCharacters m ⟨1, by omega⟩)]
        rw [ite_eq_left ⟨⟨1, by omega⟩, rfl⟩]; exact one_ne_zero
      · exact hookOneConstituent_apply_one m ⟨1, by omega⟩
    obtain ⟨hθirr, hθc, hθd⟩ := groupChar_of_sylowConstituent hθ_mem
    set θ := hookOneConstituent m ⟨1, by omega⟩ ∘ sylowTwoPowMulEquiv m
    obtain ⟨α, hαirr, hαmem⟩ :=
      (exists_wreathExtendChar_mem_irreducibleConstituents_sylowTwoPow_iff
        (hookPartition (2 ^ (m + 1)) 2) hθirr).mpr ⟨_, _, hlr11, hθc, hθc⟩
    have hE_mem : (wreathExtendChar (G := sylowTwoPowGroup m) (H := Multiplicative (ZMod 2))
        (X := ZMod 2) θ α ∘ (sylowTwoPowMulEquiv (m + 1)).symm) ∈
        sylowConstituentsOfTwoPowDeg (sylowTwoPow (m + 1)) (hookPartition (2 ^ (m + 1)) 2) 2 := by
      rw [mem_sylowConstituents_twoPow_iff']
      refine ⟨hαmem, ?_⟩
      change wreathExtendChar (G := sylowTwoPowGroup m) (H := Multiplicative (ZMod 2))
        (X := ZMod 2) θ α ((sylowTwoPowMulEquiv (m + 1)).symm 1) = (2 ^ 2 : ℂ)
      rw [map_one, wreathExtendChar_twoPow_apply_one hαirr rfl, hθd]; norm_num
    have h2card : 2 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow m)
        (hookPartition (2 ^ m) 2) 1) := by
      rw [← degTwoConstituentCount_def, degTwoConstituentCount_eq_min (by omega) _ (by omega)]
      omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ :=
      (two_le_natCard_iff (finite_sylowConstituentsOfTwoPowDeg _ _ _)).mp h2card
    obtain ⟨hψ₁, hcψ₁, hdψ₁⟩ := groupChar_of_sylowConstituent hp₁
    obtain ⟨hψ₂, hcψ₂, hdψ₂⟩ := groupChar_of_sylowConstituent hp₂
    set ψ₁ := p₁ ∘ sylowTwoPowMulEquiv m; set ψ₂ := p₂ ∘ sylowTwoPowMulEquiv m
    have hψ12 : ψ₁ ≠ ψ₂ := comp_sylowTwoPowMulEquiv_ne hp12
    have h0mem : (hookPartition (2 ^ m) 0) ∈ hookDegreeSet (sylowTwoPow m) 0 := by
      rw [hookDegreeSet_zero Nat.one_le_two_pow, hookBox_self]
      exact hookPartition_mem_hookPartitions (by omega)
    obtain ⟨L, hcL, hdL⟩ := mem_hookDegreeSet_sylowTwoPow_exists h0mem
    have hLirr : L ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m) := by
      have hi := comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv m)
        (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hcL)
      rwa [show (L ∘ (sylowTwoPowMulEquiv m).symm) ∘ sylowTwoPowMulEquiv m = L from
        funext fun w ↦ by simp] at hi
    have hψ₁L : ψ₁ ≠ L := fun h ↦ by
      have h1 : ψ₁ 1 = (2 ^ 1 : ℂ) := hdψ₁
      have hv : (2 ^ 1 : ℂ) = (2 ^ 0 : ℂ) := h1.symm.trans ((congrFun h 1).trans hdL)
      norm_num at hv
    have hψ₂L : ψ₂ ≠ L := fun h ↦ by
      have h2 : ψ₂ 1 = (2 ^ 1 : ℂ) := hdψ₂
      have hv : (2 ^ 1 : ℂ) = (2 ^ 0 : ℂ) := h2.symm.trans ((congrFun h 1).trans hdL)
      norm_num at hv
    have hI₁ := wreathIndChar_mem_sylowConstituents_twoPow (i := 1) (j := 0) hlr20
      hψ₁ hLirr hψ₁L hcψ₁ hcL hdψ₁ hdL
    have hI₂ := wreathIndChar_mem_sylowConstituents_twoPow (i := 1) (j := 0) hlr20
      hψ₂ hLirr hψ₂L hcψ₂ hcL hdψ₂ hdL
    have hI12 : wreathIndChar (G := sylowTwoPowGroup m) ψ₁ L ∘ (sylowTwoPowMulEquiv (m + 1)).symm ≠
        wreathIndChar (G := sylowTwoPowGroup m) ψ₂ L ∘ (sylowTwoPowMulEquiv (m + 1)).symm := by
      intro heq
      rcases (wreathIndChar_eq_iff hψ₁ hLirr hψ₂ hLirr).mp
          (comp_sylowTwoPowMulEquiv_symm_inj heq) with ⟨h, _⟩ | ⟨h, _⟩
      · exact hψ12 h
      · exact hψ₁L h
    have hEI₁ : wreathExtendChar (G := sylowTwoPowGroup m) (H := Multiplicative (ZMod 2))
          (X := ZMod 2) θ α ∘ (sylowTwoPowMulEquiv (m + 1)).symm ≠
        wreathIndChar (G := sylowTwoPowGroup m) ψ₁ L ∘ (sylowTwoPowMulEquiv (m + 1)).symm :=
      fun heq ↦ wreathExtendChar_ne_wreathIndChar hθirr hαirr hψ₁ hLirr hψ₁L
        (comp_sylowTwoPowMulEquiv_symm_inj heq)
    have hEI₂ : wreathExtendChar (G := sylowTwoPowGroup m) (H := Multiplicative (ZMod 2))
          (X := ZMod 2) θ α ∘ (sylowTwoPowMulEquiv (m + 1)).symm ≠
        wreathIndChar (G := sylowTwoPowGroup m) ψ₂ L ∘ (sylowTwoPowMulEquiv (m + 1)).symm :=
      fun heq ↦ wreathExtendChar_ne_wreathIndChar hθirr hαirr hψ₂ hLirr hψ₂L
        (comp_sylowTwoPowMulEquiv_symm_inj heq)
    exact (three_le_natCard_iff (finite_sylowConstituentsOfTwoPowDeg _ _ _)).mpr
      ⟨_, hE_mem, _, hI₁, _, hI₂, hEI₁, hEI₂, hI12⟩
  rcases (by omega : x = 2 ∨ x = 2 ^ (m + 1) - 3 ∨ (3 ≤ x ∧ x ≤ 2 ^ (m + 1) - 4)) with
    rfl | rfl | ⟨hx3, hx4⟩
  · exact hcase_two
  · rw [← natCard_sylowConstituentsOfTwoPowDeg_conjugate, hookPartition_conjugate hx,
      show 2 ^ (m + 1) - 1 - (2 ^ (m + 1) - 3) = 2 by omega]
    exact hcase_two
  · exact hcase_ge3 hx hx3 hx4

/-! ### Section 2: Theorem 5.10 (`thm: 2_power`, `main.tex:545–642`) -/

private theorem exists_hookBox_twoPow_aux :
    ∀ (n : ℕ) (k : ℕ), k ≤ alphaTwoPow n →
      ∃ t : ℕ, 2 ^ n < 2 * t ∧ t ≤ 2 ^ n ∧ (3 ≤ n → 2 ^ (n - 1) + 2 ≤ t) ∧
        hookDegreeSet (sylowTwoPow n) k = hookBox (2 ^ n) t ∧
        (2 ≤ k → ∀ lam ∈ hookBox (2 ^ n) (t - 1),
          3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow n) lam k))
  | 0, k, hk => by
      have hk0 : k = 0 := by rw [alphaTwoPow_zero] at hk; omega
      subst hk0
      exact ⟨1, by decide, by decide, fun h ↦ absurd h (by omega),
        hookDegreeSet_zero le_rfl _, fun h ↦ absurd h (by omega)⟩
  | 1, k, hk => by
      have hk0 : k = 0 := by rw [alphaTwoPow_one] at hk; omega
      subst hk0
      exact ⟨2, by decide, by decide, fun h ↦ absurd h (by omega),
        hookDegreeSet_zero (by decide) _, fun h ↦ absurd h (by omega)⟩
  | 2, k, hk => by
      rw [alphaTwoPow_two] at hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact ⟨4, by decide, by decide, fun h ↦ absurd h (by omega),
          hookDegreeSet_four_zero _, fun h ↦ absurd h (by omega)⟩
      · exact ⟨3, by decide, by decide, fun h ↦ absurd h (by omega),
          hookDegreeSet_four_one _, fun h ↦ absurd h (by omega)⟩
  | 3, k, hk => by
      rw [alphaTwoPow_three] at hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact ⟨8, by decide, by decide, fun _ ↦ by decide,
          hookDegreeSet_eight_zero _, fun h ↦ absurd h (by omega)⟩
      · exact ⟨7, by decide, by decide, fun _ ↦ by decide,
          hookDegreeSet_eight_one _, fun h ↦ absurd h (by omega)⟩
      · refine ⟨7, by decide, by decide, fun _ ↦ by decide, hookDegreeSet_eight_two _, ?_⟩
        intro _ lam hlam
        obtain ⟨x, hx, rfl⟩ :=
          (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp (mem_hookBox_iff.mp hlam).2
        have hxb : 2 ≤ x ∧ x ≤ 5 := by
          have := (hookPartition_mem_hookBox_iff hx).mp hlam; omega
        rcases (by omega : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl
        · exact (natCard_sylowConstituents_eight_two (sylowTwoPow 3)).2.2.ge
        · have h5 := (natCard_sylowConstituents_eight_three (sylowTwoPow 3)).2.2
          change 3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow 3) (hookPartition 8 3) 2)
          omega
        · rw [← natCard_sylowConstituentsOfTwoPowDeg_conjugate, hookPartition_conjugate hx]
          have h5 := (natCard_sylowConstituents_eight_three (sylowTwoPow 3)).2.2
          change 3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow 3) (hookPartition 8 3) 2)
          omega
        · rw [← natCard_sylowConstituentsOfTwoPowDeg_conjugate, hookPartition_conjugate hx]
          exact (natCard_sylowConstituents_eight_two (sylowTwoPow 3)).2.2.ge
  | s + 4, k, hk => by
      have hα_rec : alphaTwoPow (s + 4) = 2 * alphaTwoPow (s + 3) + 1 :=
        alphaTwoPow_succ_of_three_le (by omega)
      have hpow : 2 ^ (s + 4) = 2 ^ (s + 3) + 2 ^ (s + 3) := two_pow_succ_eq_add' (s + 3)
      have h8 : 8 ≤ 2 ^ (s + 3) :=
        le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨2 ^ (s + 4), by omega, le_rfl,
          fun _ ↦ by rw [show s + 4 - 1 = s + 3 by omega]; omega,
          hookDegreeSet_zero Nat.one_le_two_pow _, fun h ↦ absurd h (by omega)⟩
      by_cases hk1 : k = 1
      · subst hk1
        exact ⟨2 ^ (s + 4) - 1, by omega, by omega,
          fun _ ↦ by rw [show s + 4 - 1 = s + 3 by omega]; omega,
          hookDegreeSet_twoPow_one (by omega) _, fun h ↦ absurd h (by omega)⟩
      by_cases hk2 : k = 2
      · subst hk2
        have hbox : hookDegreeSet (sylowTwoPow (s + 4)) 2 =
            hookBox (2 ^ (s + 4)) (2 ^ (s + 4) - 1) := by
          refine Set.Subset.antisymm (hookDegreeSet_subset_hookBox_sub_one Nat.one_le_two_pow
            (by decide) _) ?_
          intro lam hlam
          have hmem : Equiv.cast (congrArg Nat.Partition hpow) lam ∈
              hookDiamond (hookDegreeSet (sylowTwoPow (s + 3)) 0)
                (hookDegreeSet (sylowTwoPow (s + 3)) 1) := by
            rw [hookDegreeSet_zero Nat.one_le_two_pow, hookDegreeSet_twoPow_one (by omega),
              hookBox_hookDiamond_eq_nat (by omega) le_rfl (by omega) (by omega),
              cast_mem_hookBox_iff hpow]
            rwa [show 2 ^ (s + 3) + (2 ^ (s + 3) - 1) = 2 ^ (s + 4) - 1 by omega]
          have hsub := hookDiamond_hookDegreeSet_twoPow_succ_subset (sylowTwoPow (s + 3))
            (sylowTwoPow (s + 4)) (i := 0) (j := 1) (by decide)
          have hcast_eq : Equiv.cast (congrArg Nat.Partition hpow.symm)
              (Equiv.cast (congrArg Nat.Partition hpow) lam) = lam := by
            simp
          exact hcast_eq ▸ hsub ⟨_, hmem, rfl⟩
        exact ⟨2 ^ (s + 4) - 1, by omega, by omega,
          fun _ ↦ by rw [show s + 4 - 1 = s + 3 by omega]; omega, hbox, fun _ lam hlam ↦
            three_le_natCard_sylowTwoPow_k2 (m := s + 3) (by omega)
              (by simpa [show 2 ^ (s + 4) - 1 - 1 = 2 ^ (s + 4) - 2 by omega] using hlam)⟩
      -- Main case: k ≥ 3
      have hk3 : 3 ≤ k := by omega
      have ih_all : ∀ h ≤ alphaTwoPow (s + 3),
          ∃ t : ℕ, 2 ^ (s + 3) < 2 * t ∧ t ≤ 2 ^ (s + 3) ∧ 2 ^ (s + 2) + 2 ≤ t ∧
            hookDegreeSet (sylowTwoPow (s + 3)) h = hookBox (2 ^ (s + 3)) t ∧
            (2 ≤ h → ∀ lam ∈ hookBox (2 ^ (s + 3)) (t - 1),
              3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (s + 3)) lam h)) := by
        intro h hh
        obtain ⟨t, h1, h2, h3, h4, h5⟩ := exists_hookBox_twoPow_aux (s + 3) h hh
        exact ⟨t, h1, h2, h3 (by omega), h4, h5⟩
      choose t_prev ht_lo ht_hi ht_lo2 ht_eq ht_three using ih_all
      have ht_lo' : ∀ h (hh : h ≤ alphaTwoPow (s + 3)), 2 ^ (s + 3) < 2 * (t_prev h hh - 1) := by
        intro h hh
        have hlo2 := ht_lo2 h hh
        rw [show 2 ^ (s + 3) = 2 * 2 ^ (s + 2) by rw [pow_succ, mul_comm]]
        omega
      let offPairs : Finset (ℕ × ℕ) :=
        ((Finset.range (alphaTwoPow (s + 3) + 1)) ×ˢ
          (Finset.range (alphaTwoPow (s + 3) + 1))).filter
          (fun p ↦ p.1 + p.2 = k - 1 ∧ p.1 ≠ p.2)
      let fOff : ℕ × ℕ → ℕ := fun p ↦
        if h1 : p.1 ≤ alphaTwoPow (s + 3) then
          if h2 : p.2 ≤ alphaTwoPow (s + 3) then t_prev p.1 h1 + t_prev p.2 h2 else 0
        else 0
      let M_off : ℕ := offPairs.sup fOff
      have hM_off_le : ∀ {i j : ℕ} (hi : i ≤ alphaTwoPow (s + 3)) (hj : j ≤ alphaTwoPow (s + 3)),
          i + j = k - 1 → i ≠ j → t_prev i hi + t_prev j hj ≤ M_off := by
        intro i j hi hj hsum hne
        have hmem : (i, j) ∈ offPairs := by
          simp only [offPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, hsum, hne⟩
        have hle := Finset.le_sup (f := fOff) hmem
        simpa [fOff, hi, hj] using hle
      -- Diagonal term (when k is odd, w = (k - 1) / 2 ≤ alphaTwoPow (s + 3))
      let w := (k - 1) / 2
      let diagVal : ℕ :=
        if hw : k % 2 = 1 ∧ w ≤ alphaTwoPow (s + 3) then
          let tW := t_prev w hw.2
          let lamW := hookPartition (2 ^ (s + 3)) (2 ^ (s + 3) - tW)
          if 2 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (s + 3)) lamW w) then
            2 * tW
          else 2 * tW - 1
        else 0
      let M : ℕ := max M_off diagVal
      -- Check M is attained by either an off-diagonal pair or the diagonal term, and M ≥ 2^(s+3)+2
      have hM_ne_zero : M_off ≠ 0 ∨ (k % 2 = 1 ∧ w ≤ alphaTwoPow (s + 3)) := by
        by_cases hodd : k % 2 = 1
        · exact Or.inr ⟨hodd, by omega⟩
        · left
          have hm : 2 ≤ k / 2 := by omega
          have hmα : k / 2 ≤ alphaTwoPow (s + 3) := by omega
          have hpos := hM_off_le hmα (show k / 2 - 1 ≤ alphaTwoPow (s + 3) by omega)
            (by omega) (by omega)
          have hlo := ht_lo2 (k / 2) hmα
          have h2pos : 1 ≤ 2 ^ (s + 2) := Nat.one_le_two_pow
          have hgt : 0 < M_off := lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega)
            (Nat.le_add_right _ _)) hpos
          exact Nat.ne_of_gt hgt
      have hM_bounds : 2 ^ (s + 3) + 2 ≤ M ∧ M ≤ 2 ^ (s + 4) := by
        constructor
        · rcases hM_ne_zero with hoff | hdiag
          · have hne : offPairs.Nonempty := by
              by_contra hemp; simp [Finset.not_nonempty_iff_eq_empty.mp hemp, M_off] at hoff
            obtain ⟨⟨i, j⟩, hmem, hmax⟩ := Finset.exists_mem_eq_sup offPairs hne fOff
            simp only [offPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
            have hi : i ≤ alphaTwoPow (s + 3) := by omega
            have hj : j ≤ alphaTwoPow (s + 3) := by omega
            have h1 := ht_lo2 i hi; have h2 := ht_lo2 j hj
            have hM1 : t_prev i hi + t_prev j hj ≤ M := by
              calc t_prev i hi + t_prev j hj = fOff (i, j) := by simp [fOff, hi, hj]
                _ = M_off := hmax.symm
                _ ≤ M := le_max_left _ _
            rw [show 2 ^ (s + 3) = 2 * 2 ^ (s + 2) by rw [pow_succ, mul_comm]]; omega
          · have hlo := ht_lo2 w hdiag.2
            have hM1 : 2 * t_prev w hdiag.2 - 1 ≤ M := by
              refine le_trans ?_ (le_max_right M_off diagVal)
              simp only [diagVal, hdiag, and_self, ↓reduceDIte]
              split_ifs <;> omega
            rw [show 2 ^ (s + 3) = 2 * 2 ^ (s + 2) by rw [pow_succ, mul_comm]]; omega
        · refine max_le ?_ ?_
          · refine Finset.sup_le fun ⟨i, j⟩ hmem ↦ ?_
            simp only [offPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
            have hi : i ≤ alphaTwoPow (s + 3) := by omega
            have hj : j ≤ alphaTwoPow (s + 3) := by omega
            have h1 := ht_hi i hi; have h2 := ht_hi j hj
            simp only [fOff, hi, hj, ↓reduceDIte]; omega
          · simp only [diagVal]
            split_ifs with h1 h2
            · have := ht_hi w h1.2; omega
            · have := ht_hi w h1.2; omega
            · omega
      -- Part A: hookBox (2^(s+4)) M ⊆ hookDegreeSet ∧ (∀ lam ∈ hookBox (M-1), 3 ≤ Nat.card)
      have hpartA : hookBox (2 ^ (s + 4)) M ⊆ hookDegreeSet (sylowTwoPow (s + 4)) k ∧
          ∀ lam ∈ hookBox (2 ^ (s + 4)) (M - 1),
            3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (s + 4)) lam k) := by
        by_cases hM_off : M = M_off ∧ M_off ≠ 0
        · have hne : offPairs.Nonempty := by
            by_contra hemp; simp [Finset.not_nonempty_iff_eq_empty.mp hemp, M_off] at hM_off
          obtain ⟨⟨i, j⟩, hmem, hmax⟩ := Finset.exists_mem_eq_sup offPairs hne fOff
          simp only [offPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
          have hi : i ≤ alphaTwoPow (s + 3) := by omega
          have hj : j ≤ alphaTwoPow (s + 3) := by omega
          have hM_eq : M = t_prev i hi + t_prev j hj := by
            calc M = M_off := hM_off.1
              _ = fOff (i, j) := hmax
              _ = t_prev i hi + t_prev j hj := by simp [fOff, hi, hj]
          constructor
          · intro lam hlam
            have hmemD : Equiv.cast (congrArg Nat.Partition hpow) lam ∈
                hookDiamond (hookDegreeSet (sylowTwoPow (s + 3)) i)
                  (hookDegreeSet (sylowTwoPow (s + 3)) j) := by
              rw [ht_eq i hi, ht_eq j hj,
                hookBox_hookDiamond_eq_nat (ht_lo i hi) (ht_hi i hi) (ht_lo j hj) (ht_hi j hj),
                cast_mem_hookBox_iff hpow, ← hM_eq]
              exact hlam
            have hsub := hookDiamond_hookDegreeSet_twoPow_succ_subset (sylowTwoPow (s + 3))
              (sylowTwoPow (s + 4)) hmem.2.2
            have hcast_eq : Equiv.cast (congrArg Nat.Partition hpow.symm)
                (Equiv.cast (congrArg Nat.Partition hpow) lam) = lam := by simp
            rw [show k = i + j + 1 by omega]
            exact hcast_eq ▸ hsub ⟨_, hmemD, rfl⟩
          · intro lam hlam
            have hstep : ∀ {a b : ℕ} (ha : a ≤ alphaTwoPow (s + 3)) (hb : b ≤ alphaTwoPow (s + 3)),
                2 ≤ a → a + b = k - 1 → a ≠ b → M = t_prev a ha + t_prev b hb →
                3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (s + 4)) lam k) := by
              intro a b ha hb ha2 hsum hab hMeq
              have hmemD : Equiv.cast (congrArg Nat.Partition hpow) lam ∈
                  hookDiamond (hookBox (2 ^ (s + 3)) (t_prev a ha - 1))
                    (hookBox (2 ^ (s + 3)) (t_prev b hb)) := by
                rw [hookBox_hookDiamond_eq_nat (ht_lo' a ha) (by have := ht_hi a ha; omega)
                  (ht_lo b hb) (ht_hi b hb), cast_mem_hookBox_iff hpow]
                have h2pos : 1 ≤ 2 ^ (s + 2) := Nat.one_le_two_pow
                have hposA : 1 ≤ t_prev a ha := le_trans (by omega : 1 ≤ 2 ^ (s + 2) + 2)
                  (ht_lo2 a ha)
                rwa [show t_prev a ha - 1 + t_prev b hb = M - 1 by omega]
              obtain ⟨⟨μ, hμ, ν, hν, hlr⟩, _⟩ := mem_hookDiamond_iff.mp hmemD
              have hμ3 := ht_three a ha ha2 μ hμ
              have hν1 : 1 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (s + 3)) ν b) := by
                rw [← ht_eq b hb] at hν
                have := (mem_hookDegreeSet_iff_natCard_pos (sylowTwoPow (s + 3))).mp hν; omega
              rw [show k = a + b + 1 by omega]
              exact three_le_natCard_sylowTwoPow_of_ne_deg hab hlr.ne' hμ3 hν1
            rcases (by omega : 2 ≤ i ∨ 2 ≤ j) with hi2 | hj2
            · exact hstep hi hj hi2 hmem.2.1 hmem.2.2 hM_eq
            · exact hstep hj hi hj2 (by omega) hmem.2.2.symm (by omega)
        · -- Diagonal attains M: M = diagVal > M_off
          have hdiag_cond : k % 2 = 1 ∧ w ≤ alphaTwoPow (s + 3) := by
            by_contra hnc
            have hd0 : diagVal = 0 := by simp [diagVal, hnc]
            rcases hM_ne_zero with hoff | h'
            · exact hM_off ⟨by simp [M, hd0], hoff⟩
            · exact hnc h'
          have hM_eq_diag : M = diagVal := by
            rcases le_total M_off diagVal with hle | hle
            · exact max_eq_right hle
            · exfalso
              have hMoff_eq : M = M_off := max_eq_left hle
              exact hM_off ⟨hMoff_eq, by have := hM_bounds.1; omega⟩
          -- Show w ≥ 2 (if k = 3, then w = 1, but t_prev 0 + t_prev 2 = 2^(s+4) - 1 > 2 * t_prev 1)
          have hw2 : 2 ≤ w := by
            by_contra hw_lt
            have hk_eq3 : k = 3 := by omega
            have hw1 : w = 1 := by omega
            have hα2 : 2 ≤ alphaTwoPow (s + 3) := by
              rcases (by omega : s = 0 ∨ 1 ≤ s) with rfl | hs
              · rw [alphaTwoPow_three]
              · have := alphaTwoPow_eq_of_three_le (t := s + 3) (by omega)
                have h2s : 2 ≤ 2 ^ (s + 1) :=
                  le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
                have h2s0 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
                rw [show s + 3 - 2 = s + 1 by omega, show s + 3 - 3 = s by omega] at this
                omega
            have ht0 : t_prev 0 (Nat.zero_le _) = 2 ^ (s + 3) := by
              have h := ht_eq 0 (Nat.zero_le _)
              rw [hookDegreeSet_zero Nat.one_le_two_pow] at h
              exact (hookBox_eq_hookBox_iff (ht_lo 0 _) (ht_hi 0 _) (by omega) le_rfl).mp h.symm
            have ht1 : t_prev 1 (by omega) = 2 ^ (s + 3) - 1 := by
              have h := ht_eq 1 (by omega)
              rw [hookDegreeSet_twoPow_one (by omega)] at h
              exact (hookBox_eq_hookBox_iff (ht_lo 1 _) (ht_hi 1 _) (by omega) (by omega)).mp h.symm
            have ht2 : t_prev 2 hα2 = 2 ^ (s + 3) - 1 := by
              have h := ht_eq 2 hα2
              have h2eq : hookDegreeSet (sylowTwoPow (s + 3)) 2 =
                  hookBox (2 ^ (s + 3)) (2 ^ (s + 3) - 1) := by
                rcases (by omega : s = 0 ∨ 1 ≤ s) with rfl | hs
                · exact hookDegreeSet_eight_two _
                · refine Set.Subset.antisymm (hookDegreeSet_subset_hookBox_sub_one
                    Nat.one_le_two_pow (by decide) _) ?_
                  intro lam hlam
                  have hpow' : 2 ^ (s + 3) = 2 ^ (s + 2) + 2 ^ (s + 2) :=
                    two_pow_succ_eq_add' (s + 2)
                  have h4' : 4 ≤ 2 ^ (s + 2) :=
                    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
                  have hmem : Equiv.cast (congrArg Nat.Partition hpow') lam ∈
                      hookDiamond (hookDegreeSet (sylowTwoPow (s + 2)) 0)
                        (hookDegreeSet (sylowTwoPow (s + 2)) 1) := by
                    rw [hookDegreeSet_zero Nat.one_le_two_pow,
                      hookDegreeSet_twoPow_one (by omega),
                      hookBox_hookDiamond_eq_nat (by omega) le_rfl (by omega) (by omega),
                      cast_mem_hookBox_iff hpow']
                    rwa [show 2 ^ (s + 2) + (2 ^ (s + 2) - 1) = 2 ^ (s + 3) - 1 by omega]
                  have hsub := hookDiamond_hookDegreeSet_twoPow_succ_subset (sylowTwoPow (s + 2))
                    (sylowTwoPow (s + 3)) (i := 0) (j := 1) (by decide)
                  have hcast_eq : Equiv.cast (congrArg Nat.Partition hpow'.symm)
                      (Equiv.cast (congrArg Nat.Partition hpow') lam) = lam := by simp
                  exact hcast_eq ▸ hsub ⟨_, hmem, rfl⟩
              rw [h2eq] at h
              exact (hookBox_eq_hookBox_iff (ht_lo 2 _) (ht_hi 2 _) (by omega) (by omega)).mp h.symm
            have hMoff_ge : 2 ^ (s + 4) - 1 ≤ M_off := by
              have := hM_off_le (Nat.zero_le _) hα2 (by omega) (by decide)
              rw [ht0, ht2] at this; omega
            have hdiag_le : diagVal ≤ 2 ^ (s + 4) - 2 := by
              simp only [diagVal, hdiag_cond, and_self, ↓reduceDIte]
              have htW : t_prev w hdiag_cond.2 = 2 ^ (s + 3) - 1 := by
                have heqW : t_prev w hdiag_cond.2 = t_prev 1 (by omega) := by
                  congr 1
                rw [heqW, ht1]
              split_ifs <;> omega
            exact hM_off ⟨max_eq_left (by omega), by omega⟩
          set tW := t_prev w hdiag_cond.2
          set lamW := hookPartition (2 ^ (s + 3)) (2 ^ (s + 3) - tW)
          have htW_lo := ht_lo w hdiag_cond.2
          have htW_hi := ht_hi w hdiag_cond.2
          have htW_lo' := ht_lo' w hdiag_cond.2
          have htW_lo2 := ht_lo2 w hdiag_cond.2
          have hkw : k = w + w + 1 := by omega
          by_cases hδ : 2 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (s + 3)) lamW w)
          · -- Case 2: δ = 0, M = 2 * tW
            have hM_eq : M = 2 * tW := by
              rw [hM_eq_diag]; dsimp only [diagVal]
              rw [dite_eq_left hdiag_cond]; exact ite_eq_left hδ
            have htwo_all : ∀ μ ∈ hookBox (2 ^ (s + 3)) tW,
                2 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (s + 3)) μ w) := by
              intro μ hμ
              by_cases hμ' : μ ∈ hookBox (2 ^ (s + 3)) (tW - 1)
              · exact le_trans (by decide) (ht_three w hdiag_cond.2 hw2 μ hμ')
              · obtain ⟨u, hu, rfl⟩ :=
                  (mem_hookPartitions_iff_exists_hookPartition Nat.one_le_two_pow).mp
                    (mem_hookBox_iff.mp hμ).2
                have hb1 := (hookPartition_mem_hookBox_iff hu).mp hμ
                have hb2 : ¬ (2 ^ (s + 3) - (tW - 1) ≤ u ∧ u + 1 ≤ tW - 1) := fun hc ↦
                  hμ' ((hookPartition_mem_hookBox_iff hu).mpr hc)
                rcases (by omega : u = 2 ^ (s + 3) - tW ∨ u = tW - 1) with rfl | rfl
                · exact hδ
                · rw [← natCard_sylowConstituentsOfTwoPowDeg_conjugate,
                    hookPartition_conjugate hu, show 2 ^ (s + 3) - 1 - (tW - 1) =
                      2 ^ (s + 3) - tW by omega]
                  exact hδ
            have hpart2 : ∀ lam ∈ hookBox (2 ^ (s + 4)) (M - 1),
                3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (s + 4)) lam k) := by
              intro lam hlam
              have hmemD : Equiv.cast (congrArg Nat.Partition hpow) lam ∈
                  hookDiamond (hookBox (2 ^ (s + 3)) tW) (hookBox (2 ^ (s + 3)) (tW - 1)) := by
                rw [hookBox_hookDiamond_eq_nat htW_lo htW_hi htW_lo' (by omega),
                  cast_mem_hookBox_iff hpow]
                rwa [show tW + (tW - 1) = M - 1 by omega]
              obtain ⟨⟨μ, hμ, ν, hν, hlr⟩, _⟩ := mem_hookDiamond_iff.mp hmemD
              rw [hkw]
              exact three_le_natCard_sylowTwoPow_of_two_three hlr.ne'
                (htwo_all μ hμ) (ht_three w hdiag_cond.2 hw2 ν hν)
            refine ⟨fun lam hlam ↦ ?_, hpart2⟩
            by_cases hlam' : lam ∈ hookBox (2 ^ (s + 4)) (M - 1)
            · exact (mem_hookDegreeSet_iff_natCard_pos _).mpr
                ⟨(mem_hookBox_iff.mp hlam).2, by have := hpart2 lam hlam'; omega⟩
            · obtain ⟨x, hx, rfl⟩ :=
                (mem_hookPartitions_iff_exists_hookPartition Nat.one_le_two_pow).mp
                  (mem_hookBox_iff.mp hlam).2
              have hb1 := (hookPartition_mem_hookBox_iff hx).mp hlam
              have hb2 : ¬ (2 ^ (s + 4) - (M - 1) ≤ x ∧ x + 1 ≤ M - 1) := fun hc ↦
                hlam' ((hookPartition_mem_hookBox_iff hx).mpr hc)
              have htop : hookPartition (2 ^ (s + 4)) (2 ^ (s + 4) - M) ∈
                  hookDegreeSet (sylowTwoPow (s + 4)) k := by
                let _ : Fintype (sylowTwoPowSubgroup (s + 3)) := Fintype.ofFinite _
                obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ :=
                  (two_le_natCard_iff (finite_sylowConstituentsOfTwoPowDeg _ _ _)).mp hδ
                obtain ⟨hφ₁, hc₁, hd₁⟩ := groupChar_of_sylowConstituent ha₁
                obtain ⟨hφ₂, hc₂, hd₂⟩ := groupChar_of_sylowConstituent ha₂
                have hφ12 := comp_sylowTwoPowMulEquiv_ne ha12
                have hlr : littlewoodRichardsonCoeff lamW lamW
                    (Equiv.cast (congrArg Nat.Partition hpow)
                      (hookPartition (2 ^ (s + 4)) (2 ^ (s + 4) - M))) ≠ 0 := by
                  rw [equivCast_hookPartition hpow,
                    littlewoodRichardsonCoeff_hookPartition (by omega) (by omega) (by omega)]
                  simp [show 2 ^ (s + 3) - tW + (2 ^ (s + 3) - tW) = 2 ^ (s + 4) - M by omega]
                have hmemC := wreathIndChar_mem_sylowConstituents_twoPow hlr hφ₁ hφ₂ hφ12
                  hc₁ hc₂ hd₁ hd₂
                rw [← hkw] at hmemC
                exact (mem_hookDegreeSet_iff_nonempty _).mpr
                  ⟨hookPartition_mem_hookPartitions (by omega), ⟨_, hmemC⟩⟩
              rcases (by omega : x = 2 ^ (s + 4) - M ∨ x = M - 1) with rfl | rfl
              · exact htop
              · rw [← conj_mem_hookDegreeSet_iff, hookPartition_conjugate hx,
                  show 2 ^ (s + 4) - 1 - (M - 1) = 2 ^ (s + 4) - M by omega]
                exact htop
          · -- Case 3: δ = -1, M = 2 * tW - 1
            have hM_eq : M = 2 * tW - 1 := by
              rw [hM_eq_diag]; dsimp only [diagVal]
              rw [dite_eq_left hdiag_cond]; exact ite_eq_right hδ
            constructor
            · intro lam hlam
              let _ : Fintype (sylowTwoPowSubgroup (s + 3)) := Fintype.ofFinite _
              have hmemD : Equiv.cast (congrArg Nat.Partition hpow) lam ∈
                  hookDiamond (hookBox (2 ^ (s + 3)) tW) (hookBox (2 ^ (s + 3)) (tW - 1)) := by
                rw [hookBox_hookDiamond_eq_nat htW_lo htW_hi htW_lo' (by omega),
                  cast_mem_hookBox_iff hpow]
                rwa [show tW + (tW - 1) = M by omega]
              obtain ⟨⟨μ, hμ, ν, hν, hlr⟩, _⟩ := mem_hookDiamond_iff.mp hmemD
              have hμ_ne : (sylowConstituentsOfTwoPowDeg (sylowTwoPow (s + 3)) μ w).Nonempty := by
                rw [← ht_eq w hdiag_cond.2] at hμ
                exact (mem_hookDegreeSet_iff_nonempty _).mp hμ |>.2
              obtain ⟨a, ha⟩ := hμ_ne
              obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ :=
                (two_le_natCard_iff (finite_sylowConstituentsOfTwoPowDeg _ _ _)).mp
                  (le_trans (by decide) (ht_three w hdiag_cond.2 hw2 ν hν))
              have ⟨b, hb, hab⟩ : ∃ b ∈ sylowConstituentsOfTwoPowDeg (sylowTwoPow (s + 3)) ν w,
                  a ≠ b := by
                by_cases h : a = b₁
                · exact ⟨b₂, hb₂, h ▸ hb12⟩
                · exact ⟨b₁, hb₁, h⟩
              obtain ⟨hφ, hcφ, hdφ⟩ := groupChar_of_sylowConstituent ha
              obtain ⟨hψ, hcψ, hdψ⟩ := groupChar_of_sylowConstituent hb
              have hφψ := comp_sylowTwoPowMulEquiv_ne hab
              have hmemC := wreathIndChar_mem_sylowConstituents_twoPow hlr.ne' hφ hψ hφψ
                hcφ hcψ hdφ hdψ
              rw [← hkw] at hmemC
              exact (mem_hookDegreeSet_iff_nonempty _).mpr
                ⟨(mem_hookBox_iff.mp hlam).2, ⟨_, hmemC⟩⟩
            · intro lam hlam
              have hmemD : Equiv.cast (congrArg Nat.Partition hpow) lam ∈
                  hookDiamond (hookBox (2 ^ (s + 3)) (tW - 1))
                    (hookBox (2 ^ (s + 3)) (tW - 1)) := by
                rw [hookBox_hookDiamond_eq_nat htW_lo' (by omega) htW_lo' (by omega),
                  cast_mem_hookBox_iff hpow]
                rwa [show tW - 1 + (tW - 1) = M - 1 by omega]
              obtain ⟨⟨μ, hμ, ν, hν, hlr⟩, _⟩ := mem_hookDiamond_iff.mp hmemD
              rw [hkw]
              exact three_le_natCard_sylowTwoPow_of_two_three hlr.ne'
                (le_trans (by decide) (ht_three w hdiag_cond.2 hw2 μ hμ))
                (ht_three w hdiag_cond.2 hw2 ν hν)
      -- Part B: hookDegreeSet (sylowTwoPow (s + 4)) k ⊆ hookBox (2 ^ (s + 4)) M
      have hpartB : hookDegreeSet (sylowTwoPow (s + 4)) k ⊆ hookBox (2 ^ (s + 4)) M := by
        intro lam hlam
        by_contra hnot
        -- WLOG rowLen 0 ≥ M + 1 (by conjugation invariance of both sets)
        have hstep_contra : ∀ lam' : (2 ^ (s + 4)).Partition,
            lam' ∈ hookDegreeSet (sylowTwoPow (s + 4)) k →
            M + 1 ≤ (YoungDiagram.ofPartition lam').rowLen 0 → False := by
          intro lam' hlam' hrow
          let _ : Fintype (sylowTwoPowSubgroup (s + 3)) := Fintype.ofFinite _
          let _ : Fintype (sylowTwoPowSubgroup (s + 4)) := Fintype.ofFinite _
          have hhook' : lam' ∈ hookPartitions (2 ^ (s + 4)) := hlam'.1
          obtain ⟨θ, hθconst, hθdeg⟩ := mem_hookDegreeSet_sylowTwoPow_exists hlam'
          have hθirr : (θ : TauCeti.PermutationWreathProduct (sylowTwoPowGroup (s + 3))
              (Multiplicative (ZMod 2)) (ZMod 2) → ℂ) ∈
              irreducibleCharacters ℂ (TauCeti.PermutationWreathProduct (sylowTwoPowGroup (s + 3))
                (Multiplicative (ZMod 2)) (ZMod 2)) := by
            have hi := comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv (s + 4))
              (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hθconst)
            rwa [show (θ ∘ (sylowTwoPowMulEquiv (s + 4)).symm) ∘ sylowTwoPowMulEquiv (s + 4) = θ
              from funext fun x ↦ by simp] at hi
          rcases (mem_irreducibleCharacters_cyclicWreath_two_iff
              (G := sylowTwoPowGroup (s + 3))).mp hθirr with
            ⟨ψ, hψ, α, hα, heq⟩ | ⟨θ₁, hθ₁, θ₂, hθ₂, hne, heq⟩
          · -- Subcase 1: extended character θ = X(ψ; α), k = 2 * m
            obtain ⟨m, hmα, hm⟩ := eq_two_pow_of_mem_irr_sylowTwoPowGroup hψ
            have hk2m : k = 2 * m := by
              rw [wreathExtendChar_twoPow_apply_one hα heq, hm, ← pow_mul'] at hθdeg
              exact (eq_of_two_pow_cast_eq (by simpa [mul_comm] using hθdeg)).symm
            obtain ⟨μ, hμ, ν, hν, hlr, hcμ, hcν⟩ :=
              exists_hook_lr_of_wreathExtendChar_mem_irreducibleConstituents_sylowTwoPow hhook'
                hψ hα (by rwa [← heq])
            have hμ_mem : μ ∈ hookBox (2 ^ (s + 3)) (t_prev m hmα) := by
              rw [← ht_eq m hmα]
              exact mem_hookDegreeSet_sylowTwoPow_iff.mpr ⟨hμ, _, hcμ, by simpa using hm⟩
            have hν_mem : ν ∈ hookBox (2 ^ (s + 3)) (t_prev m hmα) := by
              rw [← ht_eq m hmα]
              exact mem_hookDegreeSet_sylowTwoPow_iff.mpr ⟨hν, _, hcν, by simpa using hm⟩
            have hsub_t : t_prev m hmα ≤ t_prev (m - 1) (by omega) := by
              have hsub := hookDegreeSet_twoPow_step (t := s + 3) (by omega) (k := m) (by omega)
              rw [ht_eq m hmα, ht_eq (m - 1) (by omega)] at hsub
              exact (hookBox_subset_hookBox_iff (ht_lo m hmα) (ht_hi m hmα)).mp hsub
            have h2t_le_M : 2 * t_prev m hmα ≤ M := by
              have := hM_off_le hmα (show m - 1 ≤ alphaTwoPow (s + 3) by omega)
                (by omega) (by omega)
              have := le_max_left M_off diagVal
              omega
            have hrow_le := rowLen_zero_le_add_of_littlewoodRichardsonCoeff_ne_zero hlr
            rw [rowLen_ofPartition_cast hpow lam' 0] at hrow_le
            have hμ1 := (mem_hookBox_iff.mp hμ_mem).1.1
            have hν1 := (mem_hookBox_iff.mp hν_mem).1.1
            omega
          · -- Subcase 2 & 3: induced character θ = (θ₁ × θ₂)↑
            obtain ⟨i, hiα, hi⟩ := eq_two_pow_of_mem_irr_sylowTwoPowGroup hθ₁
            obtain ⟨j, hjα, hj⟩ := eq_two_pow_of_mem_irr_sylowTwoPowGroup hθ₂
            have hk_sum : i + j + 1 = k := by
              rw [wreathIndChar_twoPow_apply_one heq, hi, hj] at hθdeg
              exact (eq_of_two_pow_cast_eq (by rw [pow_succ, pow_add, ← hθdeg]; ring)).symm
            obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hlr, hc₁, hc₂⟩ :=
              (wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_hook_iff hhook' hθ₁ hθ₂
                hne).mp (by rwa [← heq])
            have hμ₁_mem : μ₁ ∈ hookBox (2 ^ (s + 3)) (t_prev i hiα) := by
              rw [← ht_eq i hiα]
              exact mem_hookDegreeSet_sylowTwoPow_iff.mpr ⟨hμ₁, _, hc₁, by simpa using hi⟩
            have hμ₂_mem : μ₂ ∈ hookBox (2 ^ (s + 3)) (t_prev j hjα) := by
              rw [← ht_eq j hjα]
              exact mem_hookDegreeSet_sylowTwoPow_iff.mpr ⟨hμ₂, _, hc₂, by simpa using hj⟩
            have hrow_le := rowLen_zero_le_add_of_littlewoodRichardsonCoeff_ne_zero hlr
            rw [rowLen_ofPartition_cast hpow lam' 0] at hrow_le
            have h1 := (mem_hookBox_iff.mp hμ₁_mem).1.1
            have h2 := (mem_hookBox_iff.mp hμ₂_mem).1.1
            by_cases hij : i ≠ j
            · have := hM_off_le hiα hjα (by omega) hij
              have := le_max_left M_off diagVal
              omega
            · push Not at hij; subst hij
              have hw_eq : i = w := by omega
              have hdiag_cond : k % 2 = 1 ∧ w ≤ alphaTwoPow (s + 3) := ⟨by omega, hw_eq ▸ hiα⟩
              have ht_eqW : t_prev i hiα = t_prev w hdiag_cond.2 := by subst hw_eq; rfl
              have hdiag_le_M : diagVal ≤ M := le_max_right _ _
              have h2t_sub_le : 2 * t_prev w hdiag_cond.2 - 1 ≤ M := by
                refine le_trans ?_ hdiag_le_M
                simp only [diagVal, hdiag_cond, and_self, ↓reduceDIte]
                split_ifs <;> omega
              -- Forced equalities: (μ₁)₁ = (μ₂)₁ = tW, hence μ₁ = μ₂ = lamW!
              have h1eq : (YoungDiagram.ofPartition μ₁).rowLen 0 = t_prev w hdiag_cond.2 := by omega
              have h2eq : (YoungDiagram.ofPartition μ₂).rowLen 0 = t_prev w hdiag_cond.2 := by omega
              have hμ₁_eq : μ₁ =
                  hookPartition (2 ^ (s + 3)) (2 ^ (s + 3) - t_prev w hdiag_cond.2) := by
                obtain ⟨u, hu, rfl⟩ :=
                  (mem_hookPartitions_iff_exists_hookPartition Nat.one_le_two_pow).mp hμ₁
                rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hu] at h1eq
                congr 1; omega
              have hμ₂_eq : μ₂ =
                  hookPartition (2 ^ (s + 3)) (2 ^ (s + 3) - t_prev w hdiag_cond.2) := by
                obtain ⟨u, hu, rfl⟩ :=
                  (mem_hookPartitions_iff_exists_hookPartition Nat.one_le_two_pow).mp hμ₂
                rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hu] at h2eq
                congr 1; omega
              have htwo : 2 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (s + 3))
                  (hookPartition (2 ^ (s + 3)) (2 ^ (s + 3) - t_prev w hdiag_cond.2)) w) := by
                have hmem₁ : (θ₁ ∘ (sylowTwoPowMulEquiv (s + 3)).symm) ∈
                    sylowConstituentsOfTwoPowDeg (sylowTwoPow (s + 3))
                      (hookPartition (2 ^ (s + 3)) (2 ^ (s + 3) - t_prev w hdiag_cond.2)) w := by
                  rw [mem_sylowConstituents_twoPow_iff', ← hμ₁_eq]
                  exact ⟨hc₁, by simpa [hw_eq] using hi⟩
                have hmem₂ : (θ₂ ∘ (sylowTwoPowMulEquiv (s + 3)).symm) ∈
                    sylowConstituentsOfTwoPowDeg (sylowTwoPow (s + 3))
                      (hookPartition (2 ^ (s + 3)) (2 ^ (s + 3) - t_prev w hdiag_cond.2)) w := by
                  rw [mem_sylowConstituents_twoPow_iff', ← hμ₂_eq]
                  exact ⟨hc₂, by simpa [hw_eq] using hj⟩
                exact (two_le_natCard_iff (finite_sylowConstituentsOfTwoPowDeg _ _ _)).mpr
                  ⟨_, hmem₁, _, hmem₂, fun h ↦ hne (comp_sylowTwoPowMulEquiv_symm_inj h)⟩
              have h2t_le_M : 2 * t_prev w hdiag_cond.2 ≤ M := by
                refine le_trans ?_ hdiag_le_M
                simp only [diagVal, hdiag_cond, and_self, ↓reduceDIte]
                rw [ite_eq_left htwo]
              omega
        have hbox_not : ¬ ((YoungDiagram.ofPartition lam).rowLen 0 ≤ M ∧
            (YoungDiagram.ofPartition lam).colLen 0 ≤ M) := fun hc ↦
          hnot (mem_hookBox_iff.mpr ⟨hc, hlam.1⟩)
        rcases not_and_or.mp hbox_not with hrow | hcol
        · exact hstep_contra lam hlam (by omega)
        · refine hstep_contra lam.conjugate ((conj_mem_hookDegreeSet_iff _ _).mpr hlam) ?_
          rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]; omega
      exact ⟨M, by omega, hM_bounds.2,
        fun _ ↦ by rw [show s + 4 - 1 = s + 3 by omega]; exact hM_bounds.1,
        Set.Subset.antisymm hpartB hpartA.1, fun _ ↦ hpartA.2⟩

/-- The canonical hook-box threshold $t_n^k$ for $\mathcal{H}_{2^n}^k =
\bar{\mathcal{B}}_{2^n}(t_n^k)$ when $k \le \alpha_{2^n}$ (and $0$ for $k > \alpha_{2^n}$). -/
noncomputable def hookThresholdTwoPow (n k : ℕ) : ℕ :=
  if h : k ≤ alphaTwoPow n then Classical.choose (exists_hookBox_twoPow_aux n k h) else 0

/-- Specification of `hookThresholdTwoPow` for $k \le \alpha_{2^n}$:
$2^n < 2 t_n^k$, $t_n^k \le 2^n$, $t_n^k \ge 2^{n-1} + 2$ for $n \ge 3$,
$\mathcal{H}_{2^n}^k = \bar{\mathcal{B}}_{2^n}(t_n^k)$, and every
$\lambda \in \bar{\mathcal{B}}_{2^n}(t_n^k - 1)$ has at least $3$ distinct irreducible
constituents of degree $2^k$ whenever $k \ge 2$. -/
theorem hookThresholdTwoPow_spec {n k : ℕ} (hk : k ≤ alphaTwoPow n) :
    2 ^ n < 2 * hookThresholdTwoPow n k ∧ hookThresholdTwoPow n k ≤ 2 ^ n ∧
      (3 ≤ n → 2 ^ (n - 1) + 2 ≤ hookThresholdTwoPow n k) ∧
      hookDegreeSet (sylowTwoPow n) k = hookBox (2 ^ n) (hookThresholdTwoPow n k) ∧
      (2 ≤ k → ∀ lam ∈ hookBox (2 ^ n) (hookThresholdTwoPow n k - 1),
        3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow n) lam k)) := by
  simpa [hookThresholdTwoPow, hk] using Classical.choose_spec (exists_hookBox_twoPow_aux n k hk)

/-- Uniqueness of `hookThresholdTwoPow`: any $t$ with $2^n < 2 t \le 2 \cdot 2^n$ and
$\mathcal{H}_{2^n}^k = \bar{\mathcal{B}}_{2^n}(t)$ equals `hookThresholdTwoPow n k`. -/
theorem hookThresholdTwoPow_eq_of_eq {n k t : ℕ} (hk : k ≤ alphaTwoPow n)
    (P : Sylow 2 (Equiv.Perm (Fin (2 ^ n)))) (hlo : 2 ^ n < 2 * t) (hhi : t ≤ 2 ^ n)
    (heq : hookDegreeSet P k = hookBox (2 ^ n) t) :
    hookThresholdTwoPow n k = t := by
  have hspec := hookThresholdTwoPow_spec hk
  rw [hookDegreeSet_eq P (sylowTwoPow n) k, hspec.2.2.2.1] at heq
  exact (hookBox_eq_hookBox_iff hspec.1 hspec.2.1 hlo hhi).mp heq

/-- Value $t_n^0 = 2^n$. -/
theorem hookThresholdTwoPow_zero (n : ℕ) : hookThresholdTwoPow n 0 = 2 ^ n :=
  hookThresholdTwoPow_eq_of_eq (Nat.zero_le _) (sylowTwoPow n)
    (by have := Nat.two_pow_pos n; omega) le_rfl (hookDegreeSet_zero Nat.one_le_two_pow _)

/-- Value $t_n^1 = 2^n - 1$ for $n \ge 2$. -/
theorem hookThresholdTwoPow_one {n : ℕ} (hn : 2 ≤ n) : hookThresholdTwoPow n 1 = 2 ^ n - 1 := by
  have hα : 1 ≤ alphaTwoPow n := by
    rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
    · rw [alphaTwoPow_two]
    · rw [alphaTwoPow_eq_of_three_le hn3]
      have h1 : 2 ≤ 2 ^ (n - 2) :=
        le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : 1 ≤ 2 ^ (n - 3) := Nat.one_le_two_pow; omega
  have h4 : 4 ≤ 2 ^ n := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn)
  exact hookThresholdTwoPow_eq_of_eq hα (sylowTwoPow n) (by omega) (by omega)
    (hookDegreeSet_twoPow_one hn _)

/-- Value $t_n^2 = 2^n - 1$ for $n \ge 3$. -/
theorem hookThresholdTwoPow_two {n : ℕ} (hn : 3 ≤ n) : hookThresholdTwoPow n 2 = 2 ^ n - 1 := by
  have hα : 2 ≤ alphaTwoPow n := by
    rw [alphaTwoPow_eq_of_three_le hn]
    have h1 : 2 ≤ 2 ^ (n - 2) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : 1 ≤ 2 ^ (n - 3) := Nat.one_le_two_pow; omega
  have h8 : 8 ≤ 2 ^ n := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hn)
  have heq : hookDegreeSet (sylowTwoPow n) 2 = hookBox (2 ^ n) (2 ^ n - 1) := by
    rcases (by omega : n = 3 ∨ 4 ≤ n) with rfl | hn4
    · exact hookDegreeSet_eight_two _
    · refine Set.Subset.antisymm (hookDegreeSet_subset_hookBox_sub_one Nat.one_le_two_pow
        (by decide) _) ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      have hpow := two_pow_succ_eq_add' m
      intro lam hlam
      have hmem : Equiv.cast (congrArg Nat.Partition hpow) lam ∈
          hookDiamond (hookDegreeSet (sylowTwoPow m) 0) (hookDegreeSet (sylowTwoPow m) 1) := by
        rw [hookDegreeSet_zero Nat.one_le_two_pow, hookDegreeSet_twoPow_one (by omega),
          hookBox_hookDiamond_eq_nat (by omega) le_rfl (by omega) (by omega),
          cast_mem_hookBox_iff hpow]
        rwa [show 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 by omega]
      have hsub := hookDiamond_hookDegreeSet_twoPow_succ_subset (sylowTwoPow m)
        (sylowTwoPow (m + 1)) (i := 0) (j := 1) (by decide)
      have hcast_eq : Equiv.cast (congrArg Nat.Partition hpow.symm)
          (Equiv.cast (congrArg Nat.Partition hpow) lam) = lam := by simp
      exact hcast_eq ▸ hsub ⟨_, hmem, rfl⟩
  exact hookThresholdTwoPow_eq_of_eq hα (sylowTwoPow n) (by omega) (by omega) heq

/-- **Theorem 5.10** (`thm: 2_power`, `main.tex:545–642`): for every $n \ge 1$, every Sylow
$2$-subgroup $P$ of $\mathfrak{S}_{2^n}$, and every $k \in [0, \alpha_{2^n}]$:
1. there exists $t \in [2^{n-1} + 1, 2^n]$ such that
   $\mathcal{H}_{2^n}^k = \bar{\mathcal{B}}_{2^n}(t)$;
2. if $k > 1$, then for every $\lambda \in \bar{\mathcal{B}}_{2^n}(t - 1)$,
   $\chi^\lambda \downarrow_P$ has at least three distinct irreducible constituents of degree
   $2^k$. -/
theorem exists_hookBox_twoPow {n : ℕ} (hn : 1 ≤ n)
    (P : Sylow 2 (Equiv.Perm (Fin (2 ^ n)))) {k : ℕ} (hk : k ≤ alphaTwoPow n) :
    ∃ t : ℕ, 2 ^ (n - 1) + 1 ≤ t ∧ t ≤ 2 ^ n ∧
      hookDegreeSet P k = hookBox (2 ^ n) t ∧
      (2 ≤ k → ∀ lam ∈ hookBox (2 ^ n) (t - 1),
        3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg P lam k)) := by
  have hspec := hookThresholdTwoPow_spec hk
  refine ⟨hookThresholdTwoPow n k, ?_, hspec.2.1, ?_, fun hk2 lam hlam ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hlo := hspec.1; rw [pow_succ] at hlo; rw [Nat.add_sub_cancel]; omega
  · rw [hookDegreeSet_eq P (sylowTwoPow n) k]; exact hspec.2.2.2.1
  · rw [natCard_sylowConstituentsOfTwoPowDeg_eq P (sylowTwoPow n)]
    exact hspec.2.2.2.2 hk2 lam hlam

/-! ### Section 3: Theorem 5.11 (`thm: generic_case`, `main.tex:644–676`) -/

private theorem exists_hookBox_generic_aux {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ alphaNat n) :
    ∃ T : ℕ, n < 2 * T ∧ T ≤ n ∧
      hookDegreeSet (binarySylow n) k = hookBox n T ∧
      (2 ≤ k → ∀ lam ∈ hookBox n (T - 1),
        3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (binarySylow n) lam k)) := by
  let e : Fin (binaryExponents n).length → ℕ := fun i ↦ (binaryExponents n).get i
  have hlen : 1 ≤ (binaryExponents n).length := by
    by_contra h0
    have hl0 : (binaryExponents n).length = 0 := by omega
    have hnil : binaryExponents n = [] := List.eq_nil_of_length_eq_zero hl0
    have hn0 : n = 0 := binaryExponents_eq_nil_iff.mp hnil
    omega
  have hsum_e : ∑ i, 2 ^ e i = n := sum_two_pow_binaryExponents n
  have hstrict : StrictAnti e := fun i j hij ↦
    List.pairwise_iff_get.mp (binaryExponents_sorted_gt n) i j hij
  have hα_sum : ∑ i, alphaTwoPow (e i) = alphaNat n :=
    (alphaNat_eq_sum_of_strictAnti hstrict hsum_e).symm
  -- Finite set of valid degree-exponent tuples j : Fin r → ℕ
  let box : Finset (Fin (binaryExponents n).length → ℕ) :=
    Fintype.piFinset fun i ↦ Finset.range (alphaTwoPow (e i) + 1)
  let validJ : Finset (Fin (binaryExponents n).length → ℕ) :=
    box.filter fun j ↦ ∑ i, j i = k
  have hmem_validJ : ∀ j : Fin (binaryExponents n).length → ℕ,
      j ∈ validJ ↔ (∀ i, j i ≤ alphaTwoPow (e i)) ∧ ∑ i, j i = k := fun j ↦ by
    simp only [validJ, box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by have := h1 i; omega, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by have := h1 i; omega, h2⟩⟩
  have hvalid_ne : validJ.Nonempty := by
    -- Existence of j ≤ alphaTwoPow ∘ e summing to k ≤ ∑ alphaTwoPow ∘ e
    have hex : ∀ {r : ℕ} (b : Fin r → ℕ) {m : ℕ}, m ≤ ∑ i, b i →
        ∃ c : Fin r → ℕ, (∀ i, c i ≤ b i) ∧ ∑ i, c i = m := by
      intro r; induction r with
      | zero => intro _ m hm; exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp at hm ⊢; omega⟩
      | succ r ih =>
        intro b m hm; rw [Fin.sum_univ_succ] at hm
        obtain ⟨c', hc', hcs⟩ := ih (fun i ↦ b i.succ) (show m - min m (b 0) ≤ _ by omega)
        refine ⟨Fin.cons (min m (b 0)) c', fun i ↦ Fin.cases (min_le_right _ _) hc' i, ?_⟩
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hcs]; omega
    obtain ⟨j, hjle, hjsum⟩ := hex (fun i ↦ alphaTwoPow (e i)) (hα_sum.symm ▸ hk)
    exact ⟨j, (hmem_validJ j).mpr ⟨hjle, hjsum⟩⟩
  let sumT : (Fin (binaryExponents n).length → ℕ) → ℕ :=
    fun j ↦ ∑ i, hookThresholdTwoPow (e i) (j i)
  obtain ⟨j₀, hj₀mem, hj₀max⟩ := Finset.exists_mem_eq_sup validJ hvalid_ne sumT
  set M := validJ.sup sumT
  obtain ⟨hj₀le, hj₀sum⟩ := (hmem_validJ j₀).mp hj₀mem
  have hM_eq : M = ∑ i, hookThresholdTwoPow (e i) (j₀ i) := hj₀max
  have hM_lo : n < 2 * M := by
    have : Nonempty (Fin (binaryExponents n).length) := ⟨⟨0, hlen⟩⟩
    calc n = ∑ i, 2 ^ e i := hsum_e.symm
      _ < ∑ i, 2 * hookThresholdTwoPow (e i) (j₀ i) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
            (hookThresholdTwoPow_spec (hj₀le i)).1
      _ = 2 * M := by rw [← Finset.mul_sum, ← hM_eq]
  have hM_hi : M ≤ n := by
    calc M = ∑ i, hookThresholdTwoPow (e i) (j₀ i) := hM_eq
      _ ≤ ∑ i, 2 ^ e i := Finset.sum_le_sum fun i _ ↦ (hookThresholdTwoPow_spec (hj₀le i)).2.1
      _ = n := hsum_e
  -- Inclusion 1: hookBox n M ⊆ hookDegreeSet (binarySylow n) k
  have hsub1 : hookBox n M ⊆ hookDegreeSet (binarySylow n) k := by
    calc hookBox n M
        = multiHookDiamond (fun i ↦ 2 ^ e i) hsum_e
            (fun i ↦ hookBox (2 ^ e i) (hookThresholdTwoPow (e i) (j₀ i))) := by
          rw [multiHookDiamond_hookBox_eq hlen (fun i ↦ 2 ^ e i) hsum_e
            (fun i ↦ hookThresholdTwoPow (e i) (j₀ i))
            (fun i ↦ (hookThresholdTwoPow_spec (hj₀le i)).1)
            (fun i ↦ (hookThresholdTwoPow_spec (hj₀le i)).2.1), ← hM_eq]
      _ = multiHookDiamond (fun i ↦ 2 ^ e i) hsum_e
            (fun i ↦ hookDegreeSet (sylowTwoPow (e i)) (j₀ i)) := by
          congr 1; funext i; exact (hookThresholdTwoPow_spec (hj₀le i)).2.2.2.1.symm
      _ ⊆ hookDegreeSet (binarySylow n) (∑ i, j₀ i) :=
          multiHookDiamond_hookDegreeSet_subset e hstrict hsum_e
            (binarySylow n) (fun i ↦ sylowTwoPow (e i)) j₀
      _ = hookDegreeSet (binarySylow n) k := by rw [hj₀sum]
  -- Inclusion 2: hookDegreeSet (binarySylow n) k ⊆ hookBox n M
  have hsub2 : hookDegreeSet (binarySylow n) k ⊆ hookBox n M := by
    let _ : Fintype (binarySylowSubgroup n) := Fintype.ofFinite _
    let _ : ∀ i : Fin (binaryExponents n).length,
        Fintype (sylowTwoPowSubgroup (e i)) := fun _ ↦ Fintype.ofFinite _
    intro lam hlam
    obtain ⟨hhook, φ', hφ'const, hφ'deg⟩ := mem_hookDegreeSet_binarySylow_iff.mp hlam
    obtain ⟨φ, hφirr, hφeq⟩ := mem_irreducibleCharacters_binarySylowGroup_iff.mp <|
      comp_mem_irreducibleCharacters_of_mulEquiv (binarySylowMulEquiv n)
        (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hφ'const)
    have hφprod : ((fun g : binarySylowGroup n ↦ ∏ i, φ i (g i)) ∘
        (binarySylowMulEquiv n).symm) = φ' := funext fun y ↦ by
      simpa using (congrFun hφeq ((binarySylowMulEquiv n).symm y)).symm
    obtain ⟨mu, hmu_hook, hlr, hmu_const⟩ :=
      (prodChar_mem_irreducibleConstituents_binarySylow_hook_iff hhook hφirr).mp
        (hφprod.symm ▸ hφ'const)
    choose j hjle hjd using fun i : Fin (binaryExponents n).length ↦
      eq_two_pow_of_mem_irr_sylowTwoPowGroup (hφirr i)
    have hjsum : ∑ i, j i = k := by
      have h1 : (φ' ∘ binarySylowMulEquiv n) 1 = (2 ^ k : ℂ) := by simpa using hφ'deg
      rw [congrFun hφeq 1, Finset.prod_congr rfl fun i _ ↦ by change φ i 1 = _; exact hjd i] at h1
      exact eq_of_two_pow_cast_eq (by rw [← Finset.prod_pow_eq_pow_sum]; simpa using h1)
    have hj_mem : j ∈ validJ := (hmem_validJ j).mpr ⟨hjle, hjsum⟩
    have hmu_box : ∀ i, mu i ∈ hookBox (2 ^ e i) (hookThresholdTwoPow (e i) (j i)) := fun i ↦ by
      rw [← (hookThresholdTwoPow_spec (hjle i)).2.2.2.1]
      exact mem_hookDegreeSet_sylowTwoPow_iff.mpr ⟨hmu_hook i, _, hmu_const i, by simpa using hjd i⟩
    have hlam_D : lam ∈ multiHookDiamond (fun i ↦ 2 ^ e i) hsum_e
        (fun i ↦ hookBox (2 ^ e i) (hookThresholdTwoPow (e i) (j i))) :=
      mem_multiHookDiamond_iff.mpr ⟨⟨mu, hmu_box, Nat.pos_of_ne_zero hlr⟩, hhook⟩
    rw [multiHookDiamond_hookBox_eq hlen (fun i ↦ 2 ^ e i) hsum_e
      (fun i ↦ hookThresholdTwoPow (e i) (j i))
      (fun i ↦ (hookThresholdTwoPow_spec (hjle i)).1)
      (fun i ↦ (hookThresholdTwoPow_spec (hjle i)).2.1)] at hlam_D
    exact hookBox_mono (Finset.le_sup (f := sumT) hj_mem) hlam_D
  -- Part (2): when k ≥ 2, every lam ∈ hookBox n (M - 1) has ≥ 3 distinct deg-2^k constituents
  refine ⟨M, hM_lo, hM_hi, Set.Subset.antisymm hsub2 hsub1, fun hk2 lam hlam ↦ ?_⟩
  -- First prove there exists i₀ with j₀ i₀ ≥ 2 (if all j₀ i ≤ 1, then two distinct indices
  -- a < b have j₀ a = j₀ b = 1, e a ≥ 3, and replacing (1, 1) by (2, 0) increases sumT by 1!)
  have hex_ge2 : ∃ i₀ : Fin (binaryExponents n).length, 2 ≤ j₀ i₀ := by
    by_contra hno; push Not at hno
    have hle1 : ∀ i, j₀ i ≤ 1 := fun i ↦ by have := hno i; omega
    let ones := Finset.univ.filter fun i : Fin (binaryExponents n).length ↦ j₀ i = 1
    have hcard_ones : ones.card = k := by
      have hsum : ∑ i, j₀ i = ∑ i ∈ ones, 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ ones)]
        · exact Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        · intro i _ hnot
          have h1 := hle1 i; simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          omega
      rw [hj₀sum, Finset.sum_const, smul_eq_mul, mul_one] at hsum; exact hsum.symm
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < ones.card)
    have ha1 : j₀ a = 1 := (Finset.mem_filter.mp ha).2
    have hb1 : j₀ b = 1 := (Finset.mem_filter.mp hb).2
    -- WLOG e a > e b
    have hordered : ∃ p q : Fin (binaryExponents n).length,
        p ≠ q ∧ j₀ p = 1 ∧ j₀ q = 1 ∧ e q < e p := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hab, ha1, hb1, hstrict hlt⟩
      · exact ⟨b, a, hab.symm, hb1, ha1, hstrict hgt⟩
    obtain ⟨p, q, hpq, hp1, hq1, he_lt⟩ := hordered
    have heq2 : 2 ≤ e q := by
      have hle := hj₀le q; rw [hq1] at hle
      by_contra hlt; rcases (by omega : e q = 0 ∨ e q = 1) with he | he
      · rw [he, alphaTwoPow_zero] at hle; omega
      · rw [he, alphaTwoPow_one] at hle; omega
    have hep3 : 3 ≤ e p := by omega
    have hαp2 : 2 ≤ alphaTwoPow (e p) := by
      rw [alphaTwoPow_eq_of_three_le hep3]
      have h1 : 2 ≤ 2 ^ (e p - 2) :=
        le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : 1 ≤ 2 ^ (e p - 3) := Nat.one_le_two_pow; omega
    let j' : Fin (binaryExponents n).length → ℕ :=
      fun i ↦ if i = p then 2 else if i = q then 0 else j₀ i
    have hj'_mem : j' ∈ validJ := by
      refine (hmem_validJ j').mpr ⟨fun i ↦ ?_, ?_⟩
      · simp only [j']; split_ifs with h1 h2
        · subst h1; exact hαp2
        · exact Nat.zero_le _
        · exact hj₀le i
      · have hdiff : ∑ i, j' i = ∑ i, j₀ i := by
          have hpair : ({p, q} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_sdiff hpair, ← Finset.sum_sdiff hpair]
          congr 1
          · exact Finset.sum_congr rfl fun i hi ↦ by
              have hni : i ≠ p ∧ i ≠ q := by simpa [Finset.mem_sdiff] using hi
              simp [j', hni.1, hni.2]
          · rw [Finset.sum_pair hpq, Finset.sum_pair hpq]
            simp [j', hpq.symm, hp1, hq1]
        rw [hdiff, hj₀sum]
    have hstrict_inc : sumT j₀ < sumT j' := by
      have hpair : ({p, q} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
      dsimp only [sumT]
      rw [← Finset.sum_sdiff hpair, ← Finset.sum_sdiff hpair]
      have hrest : ∑ i ∈ Finset.univ \ {p, q}, hookThresholdTwoPow (e i) (j₀ i) =
          ∑ i ∈ Finset.univ \ {p, q}, hookThresholdTwoPow (e i) (j' i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hni : i ≠ p ∧ i ≠ q := by simpa [Finset.mem_sdiff] using hi
          simp [j', hni.1, hni.2]
      rw [hrest, Finset.sum_pair hpq, Finset.sum_pair hpq]
      simp only [j', ↓reduceIte, hpq.symm, hp1, hq1]
      rw [hookThresholdTwoPow_one (by omega), hookThresholdTwoPow_one heq2,
        hookThresholdTwoPow_two hep3, hookThresholdTwoPow_zero (e q)]
      have h4q : 4 ≤ 2 ^ e q :=
        le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) heq2)
      omega
    have hle_M := Finset.le_sup (f := sumT) hj'_mem
    omega
  obtain ⟨i₀, hi₀2⟩ := hex_ge2
  have hei₀3 : 3 ≤ e i₀ := by
    have hle := hj₀le i₀
    by_contra hlt
    rcases (by omega : e i₀ = 0 ∨ e i₀ = 1 ∨ e i₀ = 2) with he | he | he
    · rw [he, alphaTwoPow_zero] at hle; omega
    · rw [he, alphaTwoPow_one] at hle; omega
    · rw [he, alphaTwoPow_two] at hle; omega
  let t' : Fin (binaryExponents n).length → ℕ :=
    fun i ↦ if i = i₀ then hookThresholdTwoPow (e i) (j₀ i) - 1
      else hookThresholdTwoPow (e i) (j₀ i)
  have ht'_lo : ∀ i, 2 ^ e i < 2 * t' i := fun i ↦ by
    dsimp only [t']; split_ifs with hi
    · subst hi
      have hlo2 := (hookThresholdTwoPow_spec (hj₀le i)).2.2.1 hei₀3
      have : 2 ^ e i = 2 * 2 ^ (e i - 1) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ e i)
        rw [hm, Nat.add_sub_cancel, pow_succ, mul_comm]
      omega
    · exact (hookThresholdTwoPow_spec (hj₀le i)).1
  have ht'_hi : ∀ i, t' i ≤ 2 ^ e i := fun i ↦ by
    have h := (hookThresholdTwoPow_spec (hj₀le i)).2.1
    dsimp only [t']; split_ifs <;> omega
  have ht'_sum : ∑ i, t' i = M - 1 := by
    have hsum1 : ∑ i, t' i + 1 = ∑ i, hookThresholdTwoPow (e i) (j₀ i) := by
      have hpos := (hookThresholdTwoPow_spec (hj₀le i₀)).1
      have h2pos : 1 ≤ 2 ^ e i₀ := Nat.one_le_two_pow
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, t' i =
          ∑ i ∈ Finset.univ.erase i₀, hookThresholdTwoPow (e i) (j₀ i) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [t', (Finset.mem_erase.mp hi).1]
      rw [hrest]; simp only [t', ↓reduceIte]; omega
    omega
  have hlam_D : lam ∈ multiHookDiamond (fun i ↦ 2 ^ e i) hsum_e
      (fun i ↦ hookBox (2 ^ e i) (t' i)) := by
    rw [multiHookDiamond_hookBox_eq hlen (fun i ↦ 2 ^ e i) hsum_e t' ht'_lo ht'_hi, ht'_sum]
    exact hlam
  obtain ⟨⟨mu, hmu_box, hlr⟩, _⟩ := mem_multiHookDiamond_iff.mp hlam_D
  let _ : Fintype (binarySylowSubgroup n) := Fintype.ofFinite _
  let _ : ∀ i : Fin (binaryExponents n).length,
      Fintype (sylowTwoPowSubgroup (e i)) := fun _ ↦ Fintype.ofFinite _
  have hmu_i₀3 : 3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (e i₀))
      (mu i₀) (j₀ i₀)) := by
    have hb := hmu_box i₀; simp only [t', ↓reduceIte] at hb
    exact (hookThresholdTwoPow_spec (hj₀le i₀)).2.2.2.2 hi₀2 (mu i₀) hb
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, ha12, ha13, ha23⟩ :=
    (three_le_natCard_iff (finite_sylowConstituentsOfTwoPowDeg _ _ _)).mp hmu_i₀3
  have hmu_mem : ∀ i, mu i ∈ hookDegreeSet (sylowTwoPow (e i)) (j₀ i) := fun i ↦ by
    rw [(hookThresholdTwoPow_spec (hj₀le i)).2.2.2.1]
    exact hookBox_mono (by dsimp only [t']; split_ifs <;> omega) (hmu_box i)
  choose ψ₀ hψ₀const hψ₀deg using fun i : Fin (binaryExponents n).length ↦
    mem_hookDegreeSet_sylowTwoPow_exists (hmu_mem i)
  have hψ₀irr : ∀ i, ψ₀ i ∈ irreducibleCharacters ℂ (sylowTwoPowGroup (e i)) := fun i ↦ by
    have hi := comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv (e i))
      (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ (hψ₀const i))
    rwa [show (ψ₀ i ∘ (sylowTwoPowMulEquiv (e i)).symm) ∘ sylowTwoPowMulEquiv (e i) = ψ₀ i from
      funext fun x ↦ by simp] at hi
  let mkProd : (sylowTwoPowSubgroup (e i₀) → ℂ) → (binarySylowSubgroup n → ℂ) := fun a ↦
    (fun g : binarySylowGroup n ↦
      ∏ i : Fin (binaryExponents n).length,
        if h : i = i₀ then a (sylowTwoPowMulEquiv (e i₀) (h ▸ g i)) else ψ₀ i (g i)) ∘
      (binarySylowMulEquiv n).symm
  have hmk_mem : ∀ a ∈ sylowConstituentsOfTwoPowDeg (sylowTwoPow (e i₀)) (mu i₀) (j₀ i₀),
      mkProd a ∈ sylowConstituentsOfTwoPowDeg (binarySylow n) lam k := by
    intro a ha
    obtain ⟨hφa, hca, hda⟩ := groupChar_of_sylowConstituent ha
    let φs : ∀ i : Fin (binaryExponents n).length, sylowTwoPowGroup (e i) → ℂ :=
      fun i w ↦ if h : i = i₀ then (a ∘ sylowTwoPowMulEquiv (e i₀)) (h ▸ w) else ψ₀ i w
    have hφs_irr : ∀ i, φs i ∈ irreducibleCharacters ℂ (sylowTwoPowGroup (e i)) := fun i ↦ by
      by_cases h : i = i₀
      · subst h; simpa [φs] using hφa
      · simpa [φs, h] using hψ₀irr i
    have hφs_c : ∀ i, (φs i ∘ (sylowTwoPowMulEquiv (e i)).symm) ∈ irreducibleConstituents ℂ
        ((sylowTwoPowSubgroup (e i)).resFDRep (spechtModuleℂ (mu i))).character := fun i ↦ by
      by_cases h : i = i₀
      · subst h; simpa [φs] using hca
      · simpa [φs, h] using hψ₀const i
    have hconst := (prodChar_mem_irreducibleConstituents_binarySylow_iff lam hφs_irr).mpr
      ⟨mu, hlr.ne', hφs_c⟩
    have hmk_eq : mkProd a = (fun g : binarySylowGroup n ↦ ∏ i, φs i (g i)) ∘
        (binarySylowMulEquiv n).symm := rfl
    rw [hmk_eq]
    have hdeg : ((fun g : binarySylowGroup n ↦ ∏ i, φs i (g i)) ∘
        (binarySylowMulEquiv n).symm) 1 = (2 ^ k : ℂ) := by
      change ∏ i, φs i (((binarySylowMulEquiv n).symm 1) i) = (2 ^ k : ℂ)
      rw [map_one]
      have hd_i : ∀ i, φs i (1 : sylowTwoPowGroup (e i)) = (2 ^ j₀ i : ℂ) := fun i ↦ by
        by_cases h : i = i₀
        · subst h; simpa [φs] using hda
        · simpa [φs, h] using hψ₀deg i
      change ∏ i, φs i (1 : sylowTwoPowGroup (e i)) = (2 ^ k : ℂ)
      rw [Finset.prod_congr rfl fun i _ ↦ hd_i i]
      norm_cast; rw [Finset.prod_pow_eq_pow_sum, hj₀sum]
    cases Subsingleton.elim (Fintype.ofFinite (binarySylow n).toSubgroup)
      ‹Fintype (binarySylowSubgroup n)›
    exact ⟨hconst, hdeg⟩
  have hmk_inj : ∀ {a b : sylowTwoPowSubgroup (e i₀) → ℂ},
      a ∈ sylowConstituentsOfTwoPowDeg (sylowTwoPow (e i₀)) (mu i₀) (j₀ i₀) →
      b ∈ sylowConstituentsOfTwoPowDeg (sylowTwoPow (e i₀)) (mu i₀) (j₀ i₀) →
      mkProd a = mkProd b → a = b := by
    intro a b ha hb heq
    obtain ⟨hφa, _, hda⟩ := groupChar_of_sylowConstituent ha
    obtain ⟨hφb, _, hdb⟩ := groupChar_of_sylowConstituent hb
    funext x
    let w₀ : sylowTwoPowGroup (e i₀) := (sylowTwoPowMulEquiv (e i₀)).symm x
    let g : binarySylowGroup n := fun i ↦ if h : i = i₀ then h.symm ▸ w₀ else 1
    have hval := congrFun heq (binarySylowMulEquiv n g)
    simp only [mkProd, Function.comp_apply, MulEquiv.symm_apply_apply] at hval
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)] at hval
    have hprod_eq : ∏ i ∈ Finset.univ.erase i₀,
          (if h : i = i₀ then a (sylowTwoPowMulEquiv (e i₀) (h ▸ g i)) else ψ₀ i (g i)) =
        ∏ i ∈ Finset.univ.erase i₀, (2 ^ j₀ i : ℂ) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hni := (Finset.mem_erase.mp hi).1
        simp only [hni, ↓reduceDIte, g]; exact hψ₀deg i
    have hprod_eq' : ∏ i ∈ Finset.univ.erase i₀,
          (if h : i = i₀ then b (sylowTwoPowMulEquiv (e i₀) (h ▸ g i)) else ψ₀ i (g i)) =
        ∏ i ∈ Finset.univ.erase i₀, (2 ^ j₀ i : ℂ) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hni := (Finset.mem_erase.mp hi).1
        simp only [hni, ↓reduceDIte, g]; exact hψ₀deg i
    rw [hprod_eq, hprod_eq'] at hval
    have hnz : (∏ i ∈ Finset.univ.erase i₀, (2 ^ j₀ i : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (by norm_num)
    have hax := mul_right_cancel₀ hnz hval
    simpa [g, w₀] using hax
  exact (three_le_natCard_iff (finite_sylowConstituentsOfTwoPowDeg _ _ _)).mpr
    ⟨mkProd a₁, hmk_mem a₁ ha₁, mkProd a₂, hmk_mem a₂ ha₂, mkProd a₃, hmk_mem a₃ ha₃,
      fun h ↦ ha12 (hmk_inj ha₁ ha₂ h), fun h ↦ ha13 (hmk_inj ha₁ ha₃ h),
      fun h ↦ ha23 (hmk_inj ha₂ ha₃ h)⟩

/-- The canonical hook-box threshold $T_n^k$ for $\mathcal{H}_n^k = \bar{\mathcal{B}}_n(T_n^k)$
when $n \ge 1$ and $k \le \alpha_n$ (and $0$ otherwise). -/
noncomputable def hookThreshold (n k : ℕ) : ℕ :=
  if h : 1 ≤ n ∧ k ≤ alphaNat n then
    Classical.choose (exists_hookBox_generic_aux h.1 h.2)
  else 0

/-- Specification of `hookThreshold` for $n \ge 1$ and $k \le \alpha_n$:
$n < 2 T_n^k$, $T_n^k \le n$, $\mathcal{H}_n^k = \bar{\mathcal{B}}_n(T_n^k)$, and every
$\lambda \in \bar{\mathcal{B}}_n(T_n^k - 1)$ has at least $3$ distinct irreducible constituents
of degree $2^k$ whenever $k \ge 2$. -/
theorem hookThreshold_spec {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ alphaNat n) :
    n < 2 * hookThreshold n k ∧ hookThreshold n k ≤ n ∧
      hookDegreeSet (binarySylow n) k = hookBox n (hookThreshold n k) ∧
      (2 ≤ k → ∀ lam ∈ hookBox n (hookThreshold n k - 1),
        3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (binarySylow n) lam k)) := by
  simpa [hookThreshold, hn, hk] using
    Classical.choose_spec (exists_hookBox_generic_aux hn hk)

/-- Uniqueness of `hookThreshold`: any $T$ with $n < 2 T \le 2 n$ and
$\mathcal{H}_n^k = \bar{\mathcal{B}}_n(T)$ equals `hookThreshold n k`. -/
theorem hookThreshold_eq_of_eq {n k T : ℕ} (hn : 1 ≤ n) (hk : k ≤ alphaNat n)
    (P : Sylow 2 (Equiv.Perm (Fin n))) (hlo : n < 2 * T) (hhi : T ≤ n)
    (heq : hookDegreeSet P k = hookBox n T) :
    hookThreshold n k = T := by
  have hspec := hookThreshold_spec hn hk
  rw [hookDegreeSet_eq P (binarySylow n) k, hspec.2.2.1] at heq
  exact (hookBox_eq_hookBox_iff hspec.1 hspec.2.1 hlo hhi).mp heq

/-- Compatibility on powers of $2$: $T_{2^n}^k = t_n^k$ for all $k \le \alpha_{2^n}$. -/
theorem hookThreshold_twoPow {n k : ℕ} (hk : k ≤ alphaTwoPow n) :
    hookThreshold (2 ^ n) k = hookThresholdTwoPow n k := by
  have hspec := hookThresholdTwoPow_spec hk
  exact hookThreshold_eq_of_eq Nat.one_le_two_pow (by rwa [alphaNat_twoPow])
    (sylowTwoPow n) hspec.1 hspec.2.1 hspec.2.2.2.1

/-- **Theorem 5.11** (`thm: generic_case`, `main.tex:644–676`): for every $n \ge 1$, every Sylow
$2$-subgroup $P$ of $\mathfrak{S}_n$, and every $k \in [0, \alpha_n]$:
1. there exists $T \in [1, n]$ (in fact $n / 2 < T \le n$) such that
   $\mathcal{H}_n^k = \bar{\mathcal{B}}_n(T)$;
2. if $k > 1$, then for every $\lambda \in \bar{\mathcal{B}}_n(T - 1)$,
   $\chi^\lambda \downarrow_P$ has at least three distinct irreducible constituents of degree
   $2^k$. -/
theorem exists_hookBox_generic {n : ℕ} (hn : 1 ≤ n)
    (P : Sylow 2 (Equiv.Perm (Fin n))) {k : ℕ} (hk : k ≤ alphaNat n) :
    ∃ T : ℕ, 1 ≤ T ∧ T ≤ n ∧
      hookDegreeSet P k = hookBox n T ∧
      (2 ≤ k → ∀ lam ∈ hookBox n (T - 1),
        3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg P lam k)) := by
  have hspec := hookThreshold_spec hn hk
  refine ⟨hookThreshold n k, by omega, hspec.2.1, ?_, fun hk2 lam hlam ↦ ?_⟩
  · rw [hookDegreeSet_eq P (binarySylow n) k]; exact hspec.2.2.1
  · rw [natCard_sylowConstituentsOfTwoPowDeg_eq P (binarySylow n)]
    exact hspec.2.2.2 hk2 lam hlam

end Papers.arxiv_2301_07580
