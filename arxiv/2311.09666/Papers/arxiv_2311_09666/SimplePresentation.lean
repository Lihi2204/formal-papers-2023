module

public import Papers.arxiv_2311_09666.RegularCompleteMap
public import Papers.arxiv_2311_09666.FrobeniusAffine
public import Papers.arxiv_2311_09666.CentralExtAGL
public import Mathlib.GroupTheory.PresentedGroup
public import PaperLib.GroupTheory.Presentation.Basic

import all Papers.arxiv_2311_09666.FrobeniusAffine

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gyurki, Sona Pavlikova, Jozef Siran,
   "Orientably-regular embeddings of complete multigraphs", arXiv:2311.09666,
   https://arxiv.org/abs/2311.09666, DOI: https://doi.org/10.1016/j.jctb.2024.11.004. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Simple Complete-Map Presentations, Split Extensions, and James–Jones Classification

This module formalizes Section 4 (`thm:pres` and the prime case `eq:k=1`), Proposition 2 of
Section 5 (`prop:Schur+`, repaired with $q \ne 2$ together with the $q = 2$ counterexample), and
the James–Jones (1985) classification of orientably-regular embeddings of simple complete graphs
$K_r$ used throughout `arXiv:2311.09666`.

## Main declarations

- `fgX`, `fgY`, `fgYq`, `fgW`, `simpleRelators`, `primeRelators`: free-group words and defining
  relators for $\mathrm{AGL}(1, p^k)$ (`\eqref{eq:W}`, `\eqref{eq:rel1}`–`\eqref{eq:rel3}`,
  `\eqref{eq:k=1}`).
- `simplePresEquivAffine`, `simplePresEquivAffine_of_zero`, `simplePresEquivAffine_of_one`,
  `theorem_pres`, `theorem_pres_prime_k_eq_one`: explicit presentation isomorphism
  $\langle u, v \mid \mathrm{Rels} \rangle \simeq^* \mathrm{AGL}(1, p^k)$ (Theorem 2) and its
  simplified prime-order form ($k = 1$).
- `companionAction`, `companionAction_apply_toAdd`, `prop_Schur_plus`,
  `erratum_prop_Schur_plus_q_eq_two`: transpose-companion conjugation action and split-extension
  structure $G \simeq^* C_p^k \rtimes_A C_{(q-1)t}$ for $q \notin \{2, 4\}$ (Proposition 2), plus
  the $q = 2$, $t = 2$ cyclic counterexample $C_4$.
- `simpleCompleteMap`, `isOrientablyRegularCompleteMultigraph_simpleCompleteMap`,
  `schlafliType_simpleCompleteMap`, `simpleCompleteMap_iso_iff`, `james_jones_primePow`,
  `james_jones_exists_iso_simpleCompleteMap`, `james_jones_equiv_primitivePoly`,
  `james_jones_equiv_primitivePoly_simpleCompleteMap`, `james_jones_card`,
  `james_jones_chiral_of_five_le`, `james_jones_selfDual_iff_of_four_lt`,
  `james_jones_wilson_single_orbit`: complete James–Jones (1985) classification, enumeration
  $\varphi(p^k - 1)/k$, chirality for $q \ge 5$, self-duality ($q \in \{5, 9\}$ for $q > 4$), and
  single Wilson orbit for simple complete maps.

## Source correspondence

- `main.tex` (`arXiv:2311.09666`):
  - Section 4 (`\eqref{eq:W}`–`\eqref{eq:k=1}`): `fgYq`, `fgW`,
    `simpleRelators`, `primeRelators`, `simplePresEquivAffine`, `theorem_pres`,
    `theorem_pres_prime_k_eq_one`.
  - Section 5: `companionAction`, `prop_Schur_plus`,
    `erratum_prop_Schur_plus_q_eq_two`.
  - Section 4 & Section 7 (James–Jones 1985 results for simple $K_r$): `simpleCompleteMap`,
    `james_jones_primePow`, `james_jones_exists_iso_simpleCompleteMap`,
    `james_jones_equiv_primitivePoly`, `james_jones_card`, `james_jones_chiral_of_five_le`,
    `james_jones_selfDual_iff_of_four_lt`, `james_jones_wilson_single_orbit`.

## Formalization Notes

- Proposition 2 omits the hypothesis $q \ne 2$: for $q = 2$, $t = 2$,
  $G = C_4$ is a central extension of $\mathrm{AGL}(1, 2) \cong C_2$ by $C_2$ with $G' = 1$ and
  $G \not\cong C_2 \rtimes C_2 \cong C_2 \times C_2$ (`erratum_prop_Schur_plus_q_eq_two`).
-/

public section

namespace Papers.arxiv_2311_09666

universe u

open PaperLib Polynomial TauCeti
open scoped PaperLib.RibbonGraph

/-! ### Section 1: Free-group words and simple complete map relators -/

section FreeWords

/-- First free-group generator (`x` / `u`) in `FreeGroup (Fin 2)`. -/
abbrev fgX : FreeGroup (Fin 2) := FreeGroup.of 0

/-- Second free-group generator (`y` / `v`) in `FreeGroup (Fin 2)`. -/
abbrev fgY : FreeGroup (Fin 2) := FreeGroup.of 1

/-- Parity-dependent power word `v_q`: `1` if `q` is even and `fgY ^ ((q - 1) / 2)` if `q` is
odd. -/
@[expose] def fgYq (q : ℕ) : FreeGroup (Fin 2) :=
  if Even q then 1 else fgY ^ ((q - 1) / 2)

/-- Linear-dependence relator word `W(u, v; μ)` from `\eqref{eq:W}`:
`v^k (u v v_q) v^{-k} ∏_{i=0}^{k-1} (v^i (u v v_q) v^{-i})^{a_i}`. -/
@[expose] def fgW (p k : ℕ) (μ : Polynomial (ZMod p)) : FreeGroup (Fin 2) :=
  fgY ^ k * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ k)⁻¹ *
    ((List.range k).map fun i ↦
      (fgY ^ i * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ i)⁻¹) ^ (μ.coeff i).val).prod

/-- Defining relator set `\eqref{eq:rel1}`–`\eqref{eq:rel3}` for $\mathrm{AGL}(1, p^k)$ with
monic primitive polynomial $\mu \in \mathbb{F}_p[X]$. -/
@[expose] def simpleRelators (p k : ℕ) (μ : Polynomial (ZMod p)) : Set (FreeGroup (Fin 2)) :=
  { fgY ^ (p ^ k - 1), (fgX * fgY) ^ 2, fgX ^ expectedFaceLen (p ^ k),
    (fgX * fgY * fgYq (p ^ k)) ^ p, fgW p k μ } ∪
  { r | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k - 1 ∧
      r = rcomm (fgX * fgY * fgYq (p ^ k))
        (fgY ^ i * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ i)⁻¹) }

/-- Simplified defining relator set `\eqref{eq:k=1}` for $\mathrm{AGL}(1, p)$ ($p$ odd prime,
primitive $\xi \in \mathbb{F}_p^\times$). -/
@[expose] def primeRelators (p : ℕ) (ξ : (ZMod p)ˣ) : Set (FreeGroup (Fin 2)) :=
  { fgX ^ expectedFaceLen p, fgY ^ (p - 1), (fgX * fgY) ^ 2,
    (fgX * fgY ^ ((p + 1) / 2)) ^ p,
    fgY ^ ((p + 1) / 2) * fgX * (fgX * fgY ^ ((p + 1) / 2)) ^ (ξ : ZMod p).val }

end FreeWords

/-! ### Section 2: Presentation of $\mathrm{AGL}(1, p^k)$ (Theorem 2 & prime case `k = 1`) -/

section PresentationTheorem

private theorem affineU_eq {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ) :
    affineU ξ = ⟨Multiplicative.ofAdd 1, -ξ⁻¹⟩ := rfl

private theorem affineV_eq {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ) :
    affineV ξ = ⟨1, ξ⟩ := rfl

private theorem affineVq_eq {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ) :
    affineVq p k ξ = if Even (p ^ k) then 1 else affineV ξ ^ ((p ^ k - 1) / 2) := rfl

private lemma pow_mod_eq_of_pow_eq_one {G : Type*} [Monoid G] {g : G} {m : ℕ} (hm : g ^ m = 1)
    (n : ℕ) : g ^ (n % m) = g ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n m]
  rw [pow_add, pow_mul, hm, one_pow, one_mul]

private lemma zmod_pow_add_eq {G : Type*} [Monoid G] {p : ℕ} [NeZero p] {g : G} (hg : g ^ p = 1)
    (a b : ZMod p) : g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [ZMod.val_add, pow_mod_eq_of_pow_eq_one hg, pow_add]

private lemma prime_pow_ge_two_sp {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) : 2 ≤ p ^ k :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)

private lemma simpleRelators_eval_eq_one {p k : ℕ} [Fact p.Prime] {ξ : (GaloisField p k)ˣ}
    (hξ : orderOf ξ = p ^ k - 1) :
    let f : Fin 2 → TauCeti.AffineGroup (GaloisField p k) :=
      ![affineU ξ, affineV ξ]
    ∀ r ∈ simpleRelators p k (minpoly (ZMod p) (ξ : GaloisField p k)),
      FreeGroup.lift f r = 1 := by
  intro f r hr
  have hfX : FreeGroup.lift f fgX = affineU ξ := FreeGroup.lift_apply_of
  have hfY : FreeGroup.lift f fgY = affineV ξ := FreeGroup.lift_apply_of
  have hfYq : FreeGroup.lift f (fgYq (p ^ k)) = affineVq p k ξ := by
    rw [fgYq, affineVq_eq]
    split_ifs
    · exact map_one _
    · rw [map_pow, hfY]
  rcases hr with (rfl | rfl | rfl | rfl | rfl) | ⟨i, _, _, rfl⟩
  · rw [map_pow, hfY, ← orderOf_affineV hξ, pow_orderOf_eq_one]
  · rw [map_pow, map_mul, hfX, hfY, affineU_mul_affineV_sq]
  · rw [map_pow, hfX, ← orderOf_affineU hξ, pow_orderOf_eq_one]
  · rw [map_pow, map_mul, map_mul, hfX, hfY, hfYq, affine_trans_pow_char hξ]
  · rw [fgW, map_mul, map_mul, map_mul, map_mul, map_mul, map_inv, map_pow, hfX, hfY,
      hfYq, map_list_prod, List.map_map, ← inv_pow]
    have hmap : ((List.range k).map (FreeGroup.lift f ∘ fun i ↦
        (fgY ^ i * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ i)⁻¹) ^
          ((minpoly (ZMod p) (ξ : GaloisField p k)).coeff i).val)) =
        ((List.range k).map fun i ↦
          ((affineV ξ) ^ i * (affineU ξ * affineV ξ * affineVq p k ξ) * (affineV ξ)⁻¹ ^ i) ^
            ((minpoly (ZMod p) (ξ : GaloisField p k)).coeff i).val) :=
      List.map_congr_left fun i _ ↦ by
        simp only [Function.comp_apply, map_pow, map_mul, map_inv, hfX, hfY, hfYq, inv_pow]
    rw [hmap]
    exact affine_W_relator hξ
  · simp only [map_rcomm, map_mul, map_inv, map_pow, hfX, hfY, hfYq, ← inv_pow,
      rcomm_eq_one_iff_commute]
    exact affine_trans_comm hξ i

private lemma finite_and_card_le_simplePres {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (μ : Polynomial (ZMod p)) :
    Finite (PresentedGroup (simpleRelators p k μ)) ∧
      Nat.card (PresentedGroup (simpleRelators p k μ)) ≤ p ^ k * (p ^ k - 1) := by
  set H := PresentedGroup (simpleRelators p k μ)
  let mk : FreeGroup (Fin 2) →* H := PresentedGroup.mk (simpleRelators p k μ)
  set u : H := PresentedGroup.of 0
  set v : H := PresentedGroup.of 1
  set vq : H := if Even (p ^ k) then 1 else v ^ ((p ^ k - 1) / 2)
  have hmkX : mk fgX = u := rfl
  have hmkY : mk fgY = v := rfl
  have hmkYq : mk (fgYq (p ^ k)) = vq := by
    dsimp only [fgYq, vq]; split_ifs <;> simp [hmkY]
  have hrel_v : v ^ (p ^ k - 1) = 1 := by
    have h := PresentedGroup.one_of_mem (rels := simpleRelators p k μ) (Or.inl (Or.inl rfl))
    simpa [mk, map_pow, hmkY] using h
  have hrel_p : (u * v * vq) ^ p = 1 := by
    have h := PresentedGroup.one_of_mem (rels := simpleRelators p k μ)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    simpa [mk, map_pow, map_mul, hmkX, hmkY, hmkYq] using h
  have hrel_W : v ^ k * (u * v * vq) * (v ^ k)⁻¹ *
      ((List.range k).map fun i ↦
        (v ^ i * (u * v * vq) * (v ^ i)⁻¹) ^ (μ.coeff i).val).prod = 1 := by
    have h := PresentedGroup.one_of_mem (rels := simpleRelators p k μ)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    change mk (fgW p k μ) = 1 at h
    simp only [fgW, map_mul, map_inv, map_pow, map_list_prod, List.map_map,
      hmkX, hmkY, hmkYq] at h
    have hmap : ((List.range k).map (mk ∘ fun i ↦
        (fgY ^ i * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ i)⁻¹) ^ (μ.coeff i).val)) =
        ((List.range k).map fun i ↦ (v ^ i * (u * v * vq) * (v ^ i)⁻¹) ^ (μ.coeff i).val) :=
      List.map_congr_left fun i _ ↦ by
        simp only [Function.comp_apply, map_pow, map_mul, map_inv, hmkX, hmkY, hmkYq]
    rwa [hmap] at h
  let g : ℕ → H := fun i ↦ v ^ i * (u * v * vq) * (v ^ i)⁻¹
  have hg_conj : ∀ i : ℕ, v * g i * v⁻¹ = g (i + 1) := fun i ↦ by
    simp only [g, pow_succ']; group
  have hg_pow_conj : ∀ i j : ℕ, v ^ i * g j * (v ^ i)⁻¹ = g (i + j) := fun i j ↦ by
    simp only [g, pow_add]; group
  have hg_pow_p : ∀ i : ℕ, g i ^ p = 1 := fun i ↦ by
    simp only [g, conj_pow, hrel_p, mul_one, mul_inv_cancel]
  have hrel_comm : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 → Commute (g 0) (g d) := fun d hd1 hdk ↦ by
    have h := PresentedGroup.one_of_mem (rels := simpleRelators p k μ)
      (Or.inr ⟨d, hd1, hdk, rfl⟩)
    change mk _ = 1 at h
    simp only [map_rcomm, map_mul, map_inv, map_pow, hmkX, hmkY, hmkYq,
      rcomm_eq_one_iff_commute] at h
    simpa [g] using h
  have hg_comm : ∀ i j : ℕ, i < k → j < k → Commute (g i) (g j) := fun i j hi hj ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 := (hrel_comm (j - i) (by omega) (by omega)).map (MulAut.conj (v ^ i)).toMonoidHom
      change v ^ i * g 0 * (v ^ i)⁻¹ * (v ^ i * g (j - i) * (v ^ i)⁻¹) =
        v ^ i * g (j - i) * (v ^ i)⁻¹ * (v ^ i * g 0 * (v ^ i)⁻¹) at h1
      rw [hg_pow_conj, hg_pow_conj, add_zero, Nat.add_sub_of_le (le_of_lt hlt)] at h1
      exact h1
    · exact Commute.refl _
    · have h1 := (hrel_comm (i - j) (by omega) (by omega)).map (MulAut.conj (v ^ j)).toMonoidHom
      change v ^ j * g 0 * (v ^ j)⁻¹ * (v ^ j * g (i - j) * (v ^ j)⁻¹) =
        v ^ j * g (i - j) * (v ^ j)⁻¹ * (v ^ j * g 0 * (v ^ j)⁻¹) at h1
      rw [hg_pow_conj, hg_pow_conj, add_zero, Nat.add_sub_of_le (le_of_lt hgt)] at h1
      exact Commute.symm h1
  set K : Subgroup H := Subgroup.closure (Set.range fun i : Fin k ↦ g i.val)
  have hg_mem_K : ∀ i : Fin k, g i.val ∈ K := fun i ↦ Subgroup.subset_closure ⟨i, rfl⟩
  have hK_comm : ∀ a b : K, a * b = b * a := fun a b ↦ Subtype.ext <| by
    have hcomm : ∀ x ∈ K, ∀ y ∈ K, Commute x y := fun x hx ↦
      Subgroup.closure_induction
        (by rintro _ ⟨i, rfl⟩ y hy
            exact Subgroup.closure_induction
              (by rintro _ ⟨j, rfl⟩; exact hg_comm i.val j.val i.2 j.2)
              (Commute.one_right _)
              (fun _ _ _ _ h₁ h₂ ↦ h₁.mul_right h₂)
              (fun _ _ h ↦ h.inv_right) hy)
        (fun _ _ ↦ Commute.one_left _)
        (fun _ _ _ _ h₁ h₂ y hy ↦ (h₁ y hy).mul_left (h₂ y hy))
        (fun _ _ h y hy ↦ (h y hy).inv_left) hx
    exact (hcomm a.1 a.2 b.1 b.2).eq
  let _ : CommGroup K := { (inferInstance : Group K) with mul_comm := hK_comm }
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let ψ : Multiplicative (Fin k → ZMod p) →* K :=
    { toFun := fun c ↦ ∏ i : Fin k, (⟨g i.val, hg_mem_K i⟩ : K) ^ (c.toAdd i).val
      map_one' := by simp
      map_mul' := fun c₁ c₂ ↦ by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hgp : (⟨g i.val, hg_mem_K i⟩ : K) ^ p = 1 := Subtype.ext (hg_pow_p i.val)
        exact zmod_pow_add_eq hgp (c₁.toAdd i) (c₂.toAdd i) }
  have hψ_surj : Function.Surjective ψ := by
    have hle : K ≤ ψ.range.map K.subtype := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨g i.val, hg_mem_K i⟩, ⟨Multiplicative.ofAdd (Pi.single i 1), ?_⟩, rfl⟩
      simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Finset.prod_eq_single i]
      · have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
        rw [Pi.single_eq_same, ZMod.val_one'' hp1.ne', pow_one]
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, ZMod.val_zero, pow_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    intro x
    obtain ⟨y, hy, hyx⟩ := hle x.2
    obtain ⟨c, rfl⟩ := hy
    exact ⟨c, Subtype.ext hyx⟩
  have hfin_K : Finite K := Finite.of_surjective ψ hψ_surj
  have hcard_K : Nat.card K ≤ p ^ k := by
    have hle := Nat.card_le_card_of_surjective ψ hψ_surj
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.card_zmod] at hle
  have hgk_mem_K : g k ∈ K := by
    have hprod_mem : ((List.range k).map fun i ↦ g i ^ (μ.coeff i).val).prod ∈ K := by
      refine K.list_prod_mem fun x hx ↦ ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact K.pow_mem (hg_mem_K ⟨i, List.mem_range.mp hi⟩) _
    have hgk : g k = (((List.range k).map fun i ↦ g i ^ (μ.coeff i).val).prod)⁻¹ :=
      eq_inv_of_mul_eq_one_left hrel_W
    rw [hgk]; exact K.inv_mem hprod_mem
  have hv_conj_K : ∀ x ∈ K, v * x * v⁻¹ ∈ K := fun x hx ↦
    Subgroup.closure_induction
      (by rintro _ ⟨i, rfl⟩
          rw [hg_conj]
          by_cases hlt : i.val + 1 < k
          · exact hg_mem_K ⟨i.val + 1, hlt⟩
          · have hi_eq : i.val + 1 = k := by omega
            rw [hi_eq]; exact hgk_mem_K)
      (by simp)
      (fun a b _ _ ha hb ↦ by
        have h : v * (a * b) * v⁻¹ = (v * a * v⁻¹) * (v * b * v⁻¹) := by group
        rw [h]; exact K.mul_mem ha hb)
      (fun a _ ha ↦ by
        have h : v * a⁻¹ * v⁻¹ = (v * a * v⁻¹)⁻¹ := by group
        rw [h]; exact K.inv_mem ha) hx
  have hvpow_conj_K : ∀ (n : ℕ) {x : H}, x ∈ K → v ^ n * x * (v ^ n)⁻¹ ∈ K := fun n ↦ by
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      have h : v ^ (n + 1) * x * (v ^ (n + 1))⁻¹ = v * (v ^ n * x * (v ^ n)⁻¹) * v⁻¹ := by
        rw [pow_succ']; group
      rw [h]; exact hv_conj_K _ (ih hx)
  have hge2 : 2 ≤ p ^ k := prime_pow_ge_two_sp (p := p) hk
  have hv_inv : v⁻¹ = v ^ (p ^ k - 2) := inv_eq_of_mul_eq_one_right <| by
    rw [← pow_succ', show p ^ k - 2 + 1 = p ^ k - 1 by omega, hrel_v]
  set V : Subgroup H := Subgroup.zpowers v
  have hV_conj_K : ∀ w ∈ V, ∀ x ∈ K, w * x * w⁻¹ ∈ K := fun w hw x hx ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    cases m with
    | ofNat n => simpa using hvpow_conj_K n hx
    | negSucc n =>
      have h : v ^ Int.negSucc n = v ^ ((p ^ k - 2) * (n + 1)) := by
        rw [zpow_negSucc, ← inv_pow, hv_inv, ← pow_mul]
      rw [h]; exact hvpow_conj_K _ hx
  let S : Subgroup H :=
    { carrier := { h | ∃ a ∈ K, ∃ b ∈ V, h = a * b }
      one_mem' := ⟨1, K.one_mem, 1, V.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * (b₁ * a₂ * b₁⁻¹), K.mul_mem ha₁ (hV_conj_K b₁ hb₁ a₂ ha₂),
          b₁ * b₂, V.mul_mem hb₁ hb₂, by group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨b⁻¹ * a⁻¹ * b,
          by simpa using hV_conj_K b⁻¹ (V.inv_mem hb) a⁻¹ (K.inv_mem ha),
          b⁻¹, V.inv_mem hb, by group⟩ }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of (simpleRelators p k μ), Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · have hvqV : vq ∈ V := by
        simp only [vq]; split_ifs
        · exact V.one_mem
        · exact V.pow_mem (Subgroup.mem_zpowers v) _
      refine ⟨g 0, hg_mem_K ⟨0, hk⟩, (v * vq)⁻¹,
        V.inv_mem (V.mul_mem (Subgroup.mem_zpowers v) hvqV), ?_⟩
      change u = v ^ 0 * (u * v * vq) * (v ^ 0)⁻¹ * (v * vq)⁻¹
      group
    · exact ⟨1, K.one_mem, v, Subgroup.mem_zpowers v, (one_mul v).symm⟩
  let mulMap : K × V → H := fun p ↦ p.1.1 * p.2.1
  have hmul_surj : Function.Surjective mulMap := fun h ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := (hS_top ▸ Subgroup.mem_top h : h ∈ S)
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have hfin_V : Finite V :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ k - 1, by omega, hrel_v⟩).finite_zpowers
  have hcard_V : Nat.card V ≤ p ^ k - 1 := by
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hrel_v)
  have hfin_H : Finite H := Finite.of_surjective mulMap hmul_surj
  have hcard_H : Nat.card H ≤ p ^ k * (p ^ k - 1) :=
    (Nat.card_le_card_of_surjective mulMap hmul_surj).trans <| by
      rw [Nat.card_prod]; exact Nat.mul_le_mul hcard_K hcard_V
  exact ⟨hfin_H, hcard_H⟩

/-- **Theorem 2 (`thm:pres`), explicit isomorphism**: for a primitive unit
$\xi \in \mathbb{F}_{p^k}^\times$ with minimal polynomial $\mu$ over $\mathbb{F}_p$, the
presentation `simpleRelators p k μ` is canonically isomorphic to
`TauCeti.AffineGroup (GaloisField p k)`, mapping generator `0` to `affineU ξ` and `1` to
`affineV ξ`. -/
noncomputable def simplePresEquivAffine {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    PresentedGroup (simpleRelators p k (minpoly (ZMod p) (ξ : GaloisField p k))) ≃*
      TauCeti.AffineGroup (GaloisField p k) := by
  let φ : PresentedGroup (simpleRelators p k (minpoly (ZMod p) (ξ : GaloisField p k))) →*
      TauCeti.AffineGroup (GaloisField p k) :=
    PresentedGroup.toGroup (simpleRelators_eval_eq_one hξ)
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_affineU_affineV_eq_top hξ,
      Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨PresentedGroup.of 0, PresentedGroup.toGroup.of _⟩
    · exact ⟨PresentedGroup.of 1, PresentedGroup.toGroup.of _⟩
  have ⟨hfin_H, hcard_le⟩ :=
    finite_and_card_le_simplePres hk (minpoly (ZMod p) (ξ : GaloisField p k))
  have hcard_aff : Nat.card (TauCeti.AffineGroup (GaloisField p k)) = p ^ k * (p ^ k - 1) := by
    rw [TauCeti.card_affineGroup, GaloisField.card p k (by omega)]
  let _ : Fintype (PresentedGroup (simpleRelators p k (minpoly (ZMod p) (ξ : GaloisField p k)))) :=
    Fintype.ofFinite _
  let _ : Fintype (TauCeti.AffineGroup (GaloisField p k)) := Fintype.ofFinite _
  have hcard_eq : Fintype.card
      (PresentedGroup (simpleRelators p k (minpoly (ZMod p) (ξ : GaloisField p k)))) =
      Fintype.card (TauCeti.AffineGroup (GaloisField p k)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact le_antisymm (hcard_le.trans hcard_aff.symm.le) (Nat.card_le_card_of_surjective φ hφ_surj)
  exact MulEquiv.ofBijective φ ((Fintype.bijective_iff_surjective_and_card φ).mpr
    ⟨hφ_surj, hcard_eq⟩)

/-- `simplePresEquivAffine` maps the first generator `PresentedGroup.of 0` to `affineU ξ`. -/
@[simp]
theorem simplePresEquivAffine_of_zero {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    simplePresEquivAffine hk hξ (PresentedGroup.of 0) = affineU ξ :=
  PresentedGroup.toGroup.of (simpleRelators_eval_eq_one hξ)

/-- `simplePresEquivAffine` maps the second generator `PresentedGroup.of 1` to `affineV ξ`. -/
@[simp]
theorem simplePresEquivAffine_of_one {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    simplePresEquivAffine hk hξ (PresentedGroup.of 1) = affineV ξ :=
  PresentedGroup.toGroup.of (simpleRelators_eval_eq_one hξ)

/-- **Theorem 2 (`thm:pres`)**: for every prime $p$, positive integer $k$, and monic primitive
polynomial $\mu \in \mathbb{F}_p[X]$ of degree $k$, the presented group
`PresentedGroup (simpleRelators p k μ)` is isomorphic to `TauCeti.AffineGroup (GaloisField p k)`. -/
theorem theorem_pres {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) {μ : Polynomial (ZMod p)}
    (hμ : IsMonicPrimitivePoly p k μ) :
    Nonempty (PresentedGroup (simpleRelators p k μ) ≃* TauCeti.AffineGroup (GaloisField p k)) := by
  obtain ⟨ξ, hξ, rfl⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ
  exact ⟨simplePresEquivAffine hk hξ⟩

/-- **Prime case `k = 1` (`\eqref{eq:k=1}`)**: for an odd prime $p$ and primitive unit
$\xi \in (\mathbb{Z}/p\mathbb{Z})^\times$, the five-relator presentation `primeRelators p ξ`
defines a group isomorphic to `TauCeti.AffineGroup (ZMod p)`. -/
theorem theorem_pres_prime_k_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {ξ : (ZMod p)ˣ}
    (hξ : orderOf ξ = p - 1) :
    Nonempty (PresentedGroup (primeRelators p ξ) ≃* TauCeti.AffineGroup (ZMod p)) := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hodd : ¬ Even p := fun hev ↦ hp
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp (even_iff_two_dvd.mp hev)).symm
  obtain ⟨m_odd, hm_odd⟩ := Nat.not_even_iff_odd.mp hodd
  let e : GaloisField p 1 ≃+* ZMod p := GaloisField.equivZmodP p
  let ξ' : (GaloisField p 1)ˣ := Units.map e.symm.toMonoidHom ξ
  have hξ' : orderOf ξ' = p ^ 1 - 1 := by
    rw [pow_one, ← hξ]
    exact MulEquiv.orderOf_eq (Units.mapEquiv e.symm.toMulEquiv) ξ
  let Φ : TauCeti.AffineGroup (GaloisField p 1) ≃* TauCeti.AffineGroup (ZMod p) :=
    TauCeti.AffineGroup.congr e
  let u₀ : TauCeti.AffineGroup (ZMod p) := Φ (affineU ξ')
  let v₀ : TauCeti.AffineGroup (ZMod p) := Φ (affineV ξ')
  have heξ' : e (ξ' : GaloisField p 1) = (ξ : ZMod p) := e.apply_symm_apply (ξ : ZMod p)
  have hv₀_eq : v₀ = ⟨1, ξ⟩ :=
    SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [v₀, Φ, affineV_eq]))
      (Units.ext (by simp [v₀, Φ, affineV_eq, heξ']))
  have hu₀_eq : u₀ = ⟨Multiplicative.ofAdd 1, -ξ⁻¹⟩ := by
    have hmul : u₀ * v₀ = ⟨Multiplicative.ofAdd 1, -1⟩ := by
      rw [← map_mul, affineU_mul_affineV]
      exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [Φ])) (by simp [Φ])
    apply mul_right_cancel (b := v₀)
    rw [hmul, hv₀_eq]
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp)) (by simp)
  have huvq : u₀ * v₀ ^ ((p + 1) / 2) = ⟨Multiplicative.ofAdd 1, 1⟩ := by
    have hsplit : (p + 1) / 2 = 1 + (p - 1) / 2 := by omega
    have hne : ¬ Even (p ^ 1) := by simpa using hodd
    have hvq : Φ (affineVq p 1 ξ') = v₀ ^ ((p - 1) / 2) := by
      rw [affineVq_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), pow_one, map_pow]
    rw [hsplit, pow_add, pow_one, ← mul_assoc, ← hvq, ← map_mul, ← map_mul,
      affineU_mul_affineV_mul_affineVq hξ']
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [Φ])) (by simp [Φ])
  have hv_half : v₀ ^ ((p + 1) / 2) = ⟨1, -ξ⟩ := by
    have h1 : (u₀ * v₀) * v₀ ^ ((p - 1) / 2) = ⟨Multiplicative.ofAdd 1, 1⟩ := by
      rw [mul_assoc, ← pow_succ', show (p - 1) / 2 + 1 = (p + 1) / 2 by omega]; exact huvq
    have huv : u₀ * v₀ = ⟨Multiplicative.ofAdd 1, -1⟩ := by
      rw [← map_mul, affineU_mul_affineV]
      exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [Φ])) (by simp [Φ])
    have hv_m : v₀ ^ ((p - 1) / 2) = ⟨1, -1⟩ := by
      have hsq : (u₀ * v₀) * (u₀ * v₀) = 1 := by
        rw [← sq, ← map_mul, ← map_pow, affineU_mul_affineV_sq, map_one]
      have h2 := congrArg (fun g ↦ (u₀ * v₀) * g) h1
      rw [← mul_assoc, hsq, one_mul, huv] at h2
      rw [h2]
      exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp)) (by simp)
    rw [show (p + 1) / 2 = 1 + (p - 1) / 2 by omega, pow_add, pow_one, hv_m, hv₀_eq]
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp)) (by simp)
  have hrel : ∀ r ∈ primeRelators p ξ, FreeGroup.lift ![u₀, v₀] r = 1 := by
    intro r hr
    have hfX : FreeGroup.lift ![u₀, v₀] fgX = u₀ := FreeGroup.lift_apply_of
    have hfY : FreeGroup.lift ![u₀, v₀] fgY = v₀ := FreeGroup.lift_apply_of
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [map_pow, hfX]
      have hord : orderOf u₀ = expectedFaceLen p := by
        simpa [u₀] using (MulEquiv.orderOf_eq Φ (affineU ξ')).trans (orderOf_affineU hξ')
      rw [← hord, pow_orderOf_eq_one]
    · rw [map_pow, hfY]
      have hord : orderOf v₀ = p - 1 := by
        simpa [v₀] using (MulEquiv.orderOf_eq Φ (affineV ξ')).trans (orderOf_affineV hξ')
      rw [← hord, pow_orderOf_eq_one]
    · rw [map_pow, map_mul, hfX, hfY, ← map_mul, ← map_pow, affineU_mul_affineV_sq, map_one]
    · rw [map_pow, map_mul, map_pow, hfX, hfY, huvq]
      change (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod p)) :
        TauCeti.AffineGroup (ZMod p)) ^ p = 1
      rw [← map_pow]
      exact congrArg SemidirectProduct.inl (Multiplicative.toAdd.injective (by simp))
    · rw [map_mul, map_mul, map_pow, map_pow, map_mul, map_pow, hfX, hfY, huvq, hv_half, hu₀_eq]
      have hpow : (⟨Multiplicative.ofAdd (1 : ZMod p), 1⟩ : TauCeti.AffineGroup (ZMod p)) ^
          (ξ : ZMod p).val = ⟨Multiplicative.ofAdd (ξ : ZMod p), 1⟩ := by
        change (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod p)) :
          TauCeti.AffineGroup (ZMod p)) ^ (ξ : ZMod p).val =
          SemidirectProduct.inl (Multiplicative.ofAdd (ξ : ZMod p))
        rw [← map_pow]
        exact congrArg SemidirectProduct.inl (Multiplicative.toAdd.injective (by simp))
      rw [hpow]
      exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp)) (by simp)
  let φ : PresentedGroup (primeRelators p ξ) →* TauCeti.AffineGroup (ZMod p) :=
    PresentedGroup.toGroup hrel
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    have htop : Subgroup.closure {u₀, v₀} = ⊤ := by
      have hm := congrArg (Subgroup.map Φ.toMonoidHom) (closure_affineU_affineV_eq_top hξ')
      simpa [MonoidHom.map_closure, Set.image_pair,
        Subgroup.map_top_of_surjective Φ.toMonoidHom Φ.surjective, u₀, v₀] using hm
    rw [← htop, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨PresentedGroup.of 0, PresentedGroup.toGroup.of _⟩
    · exact ⟨PresentedGroup.of 1, PresentedGroup.toGroup.of _⟩
  set H := PresentedGroup (primeRelators p ξ)
  let mk : FreeGroup (Fin 2) →* H := PresentedGroup.mk (primeRelators p ξ)
  set u : H := PresentedGroup.of 0
  set v : H := PresentedGroup.of 1
  have hmkX : mk fgX = u := rfl
  have hmkY : mk fgY = v := rfl
  have hv_ord : v ^ (p - 1) = 1 := by
    have h := PresentedGroup.one_of_mem (rels := primeRelators p ξ) (Or.inr (Or.inl rfl))
    simpa [mk, map_pow, hmkY] using h
  have huv_sq : (u * v) ^ 2 = 1 := by
    have h := PresentedGroup.one_of_mem (rels := primeRelators p ξ)
      (Or.inr (Or.inr (Or.inl rfl)))
    simpa [mk, map_pow, map_mul, hmkX, hmkY] using h
  set g : H := u * v ^ ((p + 1) / 2)
  have hg_p : g ^ p = 1 := by
    have h := PresentedGroup.one_of_mem (rels := primeRelators p ξ)
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    simpa [mk, g, map_pow, map_mul, hmkX, hmkY] using h
  have hrel5 : v ^ ((p + 1) / 2) * u * g ^ (ξ : ZMod p).val = 1 := by
    have h := PresentedGroup.one_of_mem (rels := primeRelators p ξ)
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    simpa [mk, g, map_pow, map_mul, hmkX, hmkY] using h
  have hv_conj_g : v * g * v⁻¹ = g ^ (ξ : ZMod p).val := by
    have hu_inv : v * u * v = u⁻¹ := eq_inv_of_mul_eq_one_left <| by
      rw [sq] at huv_sq; calc v * u * v * u = v * ((u * v) * (u * v)) * v⁻¹ := by group
        _ = 1 := by rw [huv_sq]; group
    have hpow_sum : v ^ ((p + 1) / 2) * v ^ ((p - 1) / 2) = v := by
      rw [← pow_add, show (p + 1) / 2 + (p - 1) / 2 = (p - 1) + 1 by omega, pow_succ, hv_ord,
        one_mul]
    have hv_rel : v ^ ((p - 1) / 2) = v * (v ^ ((p + 1) / 2))⁻¹ := by
      have hcomm : v ^ ((p - 1) / 2) * v ^ ((p + 1) / 2) = v := by
        rw [← pow_add, add_comm, pow_add]; exact hpow_sum
      exact eq_mul_inv_of_mul_eq hcomm
    have hvg : v * g * v⁻¹ = v * u * v ^ ((p - 1) / 2) := by
      simp only [g, show (p + 1) / 2 = (p - 1) / 2 + 1 by omega, pow_succ]
      group
    rw [hvg, hv_rel, ← mul_assoc, hu_inv, ← mul_inv_rev]
    exact inv_eq_of_mul_eq_one_right hrel5
  set K : Subgroup H := Subgroup.zpowers g
  set V : Subgroup H := Subgroup.zpowers v
  have hv_conj_K : ∀ x ∈ K, v * x * v⁻¹ ∈ K := fun x hx ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have h : v * g ^ m * v⁻¹ = (v * g * v⁻¹) ^ m := by rw [conj_zpow]
    rw [h, hv_conj_g]; exact K.zpow_mem (K.pow_mem (Subgroup.mem_zpowers g) _) m
  have hvpow_conj_K : ∀ (n : ℕ) {x : H}, x ∈ K → v ^ n * x * (v ^ n)⁻¹ ∈ K := fun n ↦ by
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      have h : v ^ (n + 1) * x * (v ^ (n + 1))⁻¹ = v * (v ^ n * x * (v ^ n)⁻¹) * v⁻¹ := by
        rw [pow_succ']; group
      rw [h]; exact hv_conj_K _ (ih hx)
  have hv_inv : v⁻¹ = v ^ (p - 2) := inv_eq_of_mul_eq_one_right <| by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, hv_ord]
  have hV_conj_K : ∀ w ∈ V, ∀ x ∈ K, w * x * w⁻¹ ∈ K := fun w hw x hx ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    cases m with
    | ofNat n => simpa using hvpow_conj_K n hx
    | negSucc n =>
      have h : v ^ Int.negSucc n = v ^ ((p - 2) * (n + 1)) := by
        rw [zpow_negSucc, ← inv_pow, hv_inv, ← pow_mul]
      rw [h]; exact hvpow_conj_K _ hx
  let S : Subgroup H :=
    { carrier := { h | ∃ a ∈ K, ∃ b ∈ V, h = a * b }
      one_mem' := ⟨1, K.one_mem, 1, V.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * (b₁ * a₂ * b₁⁻¹), K.mul_mem ha₁ (hV_conj_K b₁ hb₁ a₂ ha₂),
          b₁ * b₂, V.mul_mem hb₁ hb₂, by group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨b⁻¹ * a⁻¹ * b,
          by simpa using hV_conj_K b⁻¹ (V.inv_mem hb) a⁻¹ (K.inv_mem ha),
          b⁻¹, V.inv_mem hb, by group⟩ }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of (primeRelators p ξ), Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨g, Subgroup.mem_zpowers g, (v ^ ((p + 1) / 2))⁻¹,
        V.inv_mem (V.pow_mem (Subgroup.mem_zpowers v) _), by change u = _; simp [g]⟩
    · exact ⟨1, K.one_mem, v, Subgroup.mem_zpowers v, (one_mul v).symm⟩
  let mulMap : K × V → H := fun q ↦ q.1.1 * q.2.1
  have hmul_surj : Function.Surjective mulMap := fun h ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := (hS_top ▸ Subgroup.mem_top h : h ∈ S)
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have hfin_K : Finite K :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp_prime.pos, hg_p⟩).finite_zpowers
  have hfin_V : Finite V :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, by omega, hv_ord⟩).finite_zpowers
  have hfin_H : Finite H := Finite.of_surjective mulMap hmul_surj
  have hcard_le : Nat.card H ≤ p * (p - 1) :=
    (Nat.card_le_card_of_surjective mulMap hmul_surj).trans <| by
      rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers]
      exact Nat.mul_le_mul (Nat.le_of_dvd hp_prime.pos (orderOf_dvd_of_pow_eq_one hg_p))
        (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hv_ord))
  have hcard_aff : Nat.card (TauCeti.AffineGroup (ZMod p)) = p * (p - 1) := by
    rw [TauCeti.card_affineGroup, Nat.card_zmod]
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (TauCeti.AffineGroup (ZMod p)) := Fintype.ofFinite _
  have hcard_eq : Fintype.card H = Fintype.card (TauCeti.AffineGroup (ZMod p)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact le_antisymm (hcard_le.trans hcard_aff.symm.le) (Nat.card_le_card_of_surjective φ hφ_surj)
  exact ⟨MulEquiv.ofBijective φ ((Fintype.bijective_iff_surjective_and_card φ).mpr
    ⟨hφ_surj, hcard_eq⟩)⟩

end PresentationTheorem

/-! ### Section 3: Proposition 2 (`prop:Schur+`) and $q = 2$ Counterexample -/

section CompanionSplitExtension

private lemma companionTranspose_pow_order_eq_one {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    (companionTranspose k μ) ^ (p ^ k - 1) = 1 ∧ IsUnit (companionTranspose k μ) := by
  obtain ⟨ξ, hξ, rfl⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ
  exact ⟨by rw [← orderOf_companionTranspose hξ, pow_orderOf_eq_one],
    isUnit_companionTranspose hξ⟩

private noncomputable def companionMulAut {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    MulAut (Multiplicative (Fin k → ZMod p)) :=
  let uA := (companionTranspose_pow_order_eq_one hk hμ).2.unit
  { toFun := fun x ↦ Multiplicative.ofAdd (uA.val.mulVec x.toAdd)
    invFun := fun x ↦ Multiplicative.ofAdd (uA.inv.mulVec x.toAdd)
    left_inv := fun x ↦ Multiplicative.toAdd.injective <| by
      simp only [toAdd_ofAdd, Matrix.mulVec_mulVec, uA.inv_val, Matrix.one_mulVec]
    right_inv := fun x ↦ Multiplicative.toAdd.injective <| by
      simp only [toAdd_ofAdd, Matrix.mulVec_mulVec, uA.val_inv, Matrix.one_mulVec]
    map_mul' := fun x y ↦ Multiplicative.toAdd.injective <| by
      simp only [toAdd_mul, toAdd_ofAdd, Matrix.mulVec_add] }

private lemma companionMulAut_pow_apply_toAdd {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) (n : ℕ)
    (x : Multiplicative (Fin k → ZMod p)) :
    ((companionMulAut hk hμ ^ n) x).toAdd = ((companionTranspose k μ) ^ n).mulVec x.toAdd := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply]
    change (companionTranspose k μ).mulVec ((companionMulAut hk hμ ^ n) x).toAdd = _
    rw [ih, Matrix.mulVec_mulVec, pow_succ']

/-- Conjugation action of $C_{(p^k - 1)t}$ on $(\mathbb{F}_p)^k$ induced by the transpose
companion matrix `companionTranspose k μ` of a monic primitive polynomial $\mu \in \mathbb{F}_p[X]$
of degree $k \ge 1$. -/
noncomputable def companionAction {p k t : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (ht : 1 ≤ t)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    Multiplicative (ZMod ((p ^ k - 1) * t)) →* MulAut (Multiplicative (Fin k → ZMod p)) :=
  have hge2 : 2 ≤ p ^ k := prime_pow_ge_two_sp (p := p) hk
  have _ : NeZero ((p ^ k - 1) * t) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) ht)⟩
  have hpow : companionMulAut hk hμ ^ ((p ^ k - 1) * t) = 1 := by
    ext x i
    have h := congrFun (companionMulAut_pow_apply_toAdd hk hμ ((p ^ k - 1) * t) x) i
    rw [pow_mul (companionTranspose k μ), (companionTranspose_pow_order_eq_one hk hμ).1,
      one_pow, Matrix.one_mulVec] at h
    exact h
  { toFun := fun z ↦ companionMulAut hk hμ ^ z.toAdd.val
    map_one' := by simp
    map_mul' := fun z₁ z₂ ↦ zmod_pow_add_eq hpow z₁.toAdd z₂.toAdd }

/-- Evaluating `companionAction` at `Multiplicative.ofAdd (j : ZMod ((p ^ k - 1) * t))` multiplies
vectors on the left by `(companionTranspose k μ) ^ j`. -/
@[simp]
theorem companionAction_apply_toAdd {p k t : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (ht : 1 ≤ t)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) (j : ℕ) (v : Fin k → ZMod p) :
    (companionAction hk ht hμ (Multiplicative.ofAdd (j : ZMod ((p ^ k - 1) * t)))
        (Multiplicative.ofAdd v)).toAdd =
      ((companionTranspose k μ) ^ j).mulVec v := by
  have hge2 : 2 ≤ p ^ k := prime_pow_ge_two_sp (p := p) hk
  have _ : NeZero ((p ^ k - 1) * t) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) ht)⟩
  have hA : (companionTranspose k μ) ^ ((p ^ k - 1) * t) = 1 := by
    rw [pow_mul, (companionTranspose_pow_order_eq_one hk hμ).1, one_pow]
  change ((companionMulAut hk hμ ^ ((j : ZMod ((p ^ k - 1) * t)).val))
    (Multiplicative.ofAdd v)).toAdd = _
  rw [companionMulAut_pow_apply_toAdd, ZMod.val_natCast, pow_mod_eq_of_pow_eq_one hA, toAdd_ofAdd]

/-- **Proposition 2 (`prop:Schur+`), repaired for $q \notin \{2, 4\}$**: if $G$ is a central
extension of `PresentedGroup (simpleRelators p k μ)` by $N = \langle y^{p^k - 1} \rangle$ with
$\mathrm{ord}(y) = (p^k - 1)t$ and $Ny \mapsto v$, then $G' \cong C_p^k$, $G' \cap \langle y \rangle
= 1$, and $G \cong C_p^k \rtimes_A C_{(p^k - 1)t}$ via an isomorphism mapping $y$ to the canonical
generator of the cyclic complement, where $A = \mathrm{companionTranspose}\; k\; \mu$. -/
theorem prop_Schur_plus
    {p k t : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hq2 : p ^ k ≠ 2) (hq4 : p ^ k ≠ 4)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ)
    {G : Type*} [Group G] {y : G}
    (hy : orderOf y = (p ^ k - 1) * t)
    (hN_center : Subgroup.zpowers (y ^ (p ^ k - 1)) ≤ Subgroup.center G)
    [(Subgroup.zpowers (y ^ (p ^ k - 1))).Normal]
    (e : (G ⧸ Subgroup.zpowers (y ^ (p ^ k - 1))) ≃* PresentedGroup (simpleRelators p k μ))
    (ey : e (QuotientGroup.mk y) = PresentedGroup.of 1) :
    (Nonempty (commutator G ≃* Multiplicative (Fin k → ZMod p)) ∧
      commutator G ⊓ Subgroup.zpowers y = ⊥) ∧
    ∃ φ : G ≃* Multiplicative (Fin k → ZMod p) ⋊[companionAction hk ht hμ]
      Multiplicative (ZMod ((p ^ k - 1) * t)),
      φ y = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
  obtain ⟨ξ, hξ, rfl⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ
  set N := Subgroup.zpowers (y ^ (p ^ k - 1))
  let eA : (G ⧸ N) ≃* TauCeti.AffineGroup (GaloisField p k) :=
    e.trans (simplePresEquivAffine hk hξ)
  have heA_y : eA (QuotientGroup.mk y) = affineV ξ := by
    change simplePresEquivAffine hk hξ (e (QuotientGroup.mk y)) = affineV ξ
    rw [ey, simplePresEquivAffine_of_one]
  have hP := prop_Schur_ne_two_four hk ht y hy hN_center eA hq2 hq4
  have ⟨hfin_G, hcard_G⟩ := card_eq_of_centralExtAGL hk ht y hy eA
  set π : G →* TauCeti.AffineGroup (GaloisField p k) := eA.toMonoidHom.comp (QuotientGroup.mk' N)
  have hπ_y : π y = affineV ξ := heA_y
  have hπ_surj : Function.Surjective π := eA.surjective.comp (QuotientGroup.mk'_surjective N)
  have hπ_ker : π.ker = N := by ext g; simp [π]
  have hge2 : 2 ≤ p ^ k := prime_pow_ge_two_sp (p := p) hk
  have hge3 : 3 ≤ p ^ k := by omega
  have _ : Nontrivial (GaloisField p k)ˣ := Finite.one_lt_card_iff_nontrivial.mp <| by
    rw [Nat.card_units, GaloisField.card p k (by omega)]; omega
  have hcomm_map : (commutator G).map π = TauCeti.affineTranslationSubgroup (GaloisField p k) := by
    rw [map_commutator_of_surjective hπ_surj,
      TauCeti.AffineGroup.commutator_eq_translation (GaloisField p k)]
  let f_tr : commutator G →* TauCeti.affineTranslationSubgroup (GaloisField p k) :=
    { toFun := fun g ↦ ⟨π g.1, hcomm_map ▸ ⟨g.1, g.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul π _ _) }
  let e_tr : commutator G ≃* TauCeti.affineTranslationSubgroup (GaloisField p k) :=
    MulEquiv.ofBijective f_tr ⟨fun a b hab ↦ Subtype.ext <| inv_mul_eq_one.mp <|
      Subgroup.mem_bot.mp <| hP.1 ▸ (⟨(commutator G).mul_mem ((commutator G).inv_mem a.2) b.2,
        hπ_ker ▸ (MonoidHom.mem_ker.mpr <| by
          rw [map_mul, map_inv, inv_mul_eq_one]; exact congrArg Subtype.val hab)⟩ :
        a.1⁻¹ * b.1 ∈ commutator G ⊓ N),
      fun ⟨u, hu⟩ ↦ by obtain ⟨g, hg, rfl⟩ := hcomm_map ▸ hu; exact ⟨⟨g, hg⟩, rfl⟩⟩
  let e_inl : Multiplicative (GaloisField p k) ≃*
      TauCeti.affineTranslationSubgroup (GaloisField p k) :=
    { toFun := fun x ↦ ⟨SemidirectProduct.inl x, by simp⟩
      invFun := fun u ↦ u.1.left
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ Subtype.ext (SemidirectProduct.ext rfl
        ((TauCeti.mem_affineTranslationSubgroup_iff u.1).mp u.2).symm)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  let e_vec : Multiplicative (Fin k → ZMod p) ≃* commutator G :=
    (powerBasisEquiv ξ hξ).toAddEquiv.toMultiplicative.trans (e_tr.trans e_inl.symm).symm
  have hπ_evec : ∀ v : Fin k → ZMod p,
      π (e_vec (Multiplicative.ofAdd v) : G) =
        SemidirectProduct.inl (Multiplicative.ofAdd (powerBasisEquiv ξ hξ v)) := fun v ↦
    congrArg Subtype.val
      (e_tr.apply_symm_apply (e_inl (Multiplicative.ofAdd (powerBasisEquiv ξ hξ v))))
  have hconj_y : ∀ v : Fin k → ZMod p,
      y * (e_vec (Multiplicative.ofAdd v) : G) * y⁻¹ =
        (e_vec (Multiplicative.ofAdd
          ((companionTranspose k (minpoly (ZMod p) (ξ : GaloisField p k))).mulVec v)) : G) :=
    fun v ↦ by
      let lhs : commutator G := ⟨y * (e_vec (Multiplicative.ofAdd v) : G) * y⁻¹,
        (inferInstance : (commutator G).Normal).conj_mem _ (e_vec _).2 y⟩
      suffices lhs = e_vec (Multiplicative.ofAdd
          ((companionTranspose k (minpoly (ZMod p) (ξ : GaloisField p k))).mulVec v)) by
        exact congrArg Subtype.val this
      apply e_tr.injective
      apply Subtype.ext
      change π (y * (e_vec (Multiplicative.ofAdd v) : G) * y⁻¹) =
        π (e_vec (Multiplicative.ofAdd
          ((companionTranspose k (minpoly (ZMod p) (ξ : GaloisField p k))).mulVec v)) : G)
      rw [map_mul, map_mul, map_inv, hπ_y, hπ_evec, hπ_evec]
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (by simp [affineV_eq])
      have hv_inv : (affineV ξ)⁻¹ = ⟨1, ξ⁻¹⟩ := by
        rw [affineV_eq]
        exact inv_eq_of_mul_eq_one_right (SemidirectProduct.ext (by simp) (by simp))
      rw [hv_inv, affineV_eq]
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, toAdd_mul, toAdd_ofAdd,
        toAdd_one, TauCeti.affineAction_apply_toAdd, zero_add, mul_zero, add_zero]
      exact (powerBasisEquiv_companionTranspose_mulVec ξ hξ v).symm
  have hconj_pow : ∀ (j : ℕ) (v : Fin k → ZMod p),
      y ^ j * (e_vec (Multiplicative.ofAdd v) : G) * (y ^ j)⁻¹ =
        (e_vec (Multiplicative.ofAdd
          (((companionTranspose k (minpoly (ZMod p) (ξ : GaloisField p k))) ^ j).mulVec v)) : G) :=
    fun j ↦ by
      induction j with
      | zero => intro v; simp
      | succ j ih =>
        intro v
        have hstep : y ^ (j + 1) * (e_vec (Multiplicative.ofAdd v) : G) * (y ^ (j + 1))⁻¹ =
            y * (y ^ j * (e_vec (Multiplicative.ofAdd v) : G) * (y ^ j)⁻¹) * y⁻¹ := by
          rw [pow_succ']; group
        rw [hstep, ih, hconj_y, Matrix.mulVec_mulVec, pow_succ']
  have _ : NeZero ((p ^ k - 1) * t) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) ht)⟩
  have hy_pow : y ^ ((p ^ k - 1) * t) = 1 := hy ▸ pow_orderOf_eq_one y
  let fL : Multiplicative (Fin k → ZMod p) →* G := (commutator G).subtype.comp e_vec.toMonoidHom
  let fR : Multiplicative (ZMod ((p ^ k - 1) * t)) →* G :=
    { toFun := fun z ↦ y ^ z.toAdd.val
      map_one' := by simp
      map_mul' := fun z₁ z₂ ↦ zmod_pow_add_eq hy_pow z₁.toAdd z₂.toAdd }
  have hcompat : ∀ z : Multiplicative (ZMod ((p ^ k - 1) * t)),
      fL.comp (companionAction hk ht hμ z).toMonoidHom = (MulAut.conj (fR z)).toMonoidHom.comp fL :=
    fun z ↦ MonoidHom.ext fun x ↦ by
      have hz_eq : z = Multiplicative.ofAdd (z.toAdd.val : ZMod ((p ^ k - 1) * t)) :=
        Multiplicative.toAdd.injective (by simp)
      have hx_eq : x = Multiplicative.ofAdd x.toAdd := rfl
      change (e_vec (companionAction hk ht hμ z x) : G) =
        y ^ z.toAdd.val * (e_vec x : G) * (y ^ z.toAdd.val)⁻¹
      rw [hx_eq, hconj_pow z.toAdd.val x.toAdd]
      congr 2
      apply Multiplicative.toAdd.injective
      have hact := companionAction_apply_toAdd hk ht hμ z.toAdd.val x.toAdd
      rw [← hz_eq] at hact
      exact hact.trans (toAdd_ofAdd _).symm
  let Ψ : Multiplicative (Fin k → ZMod p) ⋊[companionAction hk ht hμ]
      Multiplicative (ZMod ((p ^ k - 1) * t)) →* G :=
    SemidirectProduct.lift fL fR hcompat
  have hΨ_inj : Function.Injective Ψ := (injective_iff_map_eq_one Ψ).mpr fun ⟨x, z⟩ hxz ↦ by
    have hmul : fL x * fR z = 1 := hxz
    have hx_mem : fL x ∈ commutator G ⊓ Subgroup.zpowers y :=
      ⟨(e_vec x).2, eq_inv_of_mul_eq_one_left hmul ▸
        (Subgroup.zpowers y).inv_mem (pow_mem (Subgroup.mem_zpowers y) _)⟩
    have hx1 : fL x = 1 := Subgroup.mem_bot.mp (hP.2.1 ▸ hx_mem)
    have hx_eq : x = 1 := e_vec.injective (Subtype.ext (by simpa [fL] using hx1))
    rw [hx1, one_mul] at hmul
    change y ^ z.toAdd.val = 1 at hmul
    have hdvd : (p ^ k - 1) * t ∣ z.toAdd.val := by
      have h := orderOf_dvd_of_pow_eq_one hmul
      rwa [hy] at h
    have hlt : z.toAdd.val < (p ^ k - 1) * t := ZMod.val_lt z.toAdd
    have hz0 : z.toAdd.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    have hz_eq : z = 1 := Multiplicative.toAdd.injective ((ZMod.val_eq_zero z.toAdd).mp hz0)
    exact SemidirectProduct.ext hx_eq hz_eq
  have hcard_dom : Nat.card (Multiplicative (Fin k → ZMod p) ⋊[companionAction hk ht hμ]
      Multiplicative (ZMod ((p ^ k - 1) * t))) = Nat.card G := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
      Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_zmod,
      Nat.card_zmod, hcard_G, mul_assoc]
  have hΨ_bij : Function.Bijective Ψ := hΨ_inj.bijective_of_nat_card_le (le_of_eq hcard_dom.symm)
  let φ := (MulEquiv.ofBijective Ψ hΨ_bij).symm
  refine ⟨⟨hP.2.2.2.1, hP.2.1⟩, φ, (MulEquiv.ofBijective Ψ hΨ_bij).injective ?_⟩
  rw [MulEquiv.apply_symm_apply]
  change y = Ψ (SemidirectProduct.inr (Multiplicative.ofAdd 1))
  rw [SemidirectProduct.lift_inr]
  have h1lt : 1 < (p ^ k - 1) * t := by
    have : 2 ≤ (p ^ k - 1) * 1 := by omega
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left (p ^ k - 1) ht)
  change y = y ^ (1 : ZMod ((p ^ k - 1) * t)).val
  rw [ZMod.val_one'' (by omega), pow_one]

/-- **Erratum 1 counterexample (`prop:Schur+` at $q = 2$, $t = 2$)**: the cyclic group
$G = C_4 = \langle x, y \rangle$ with $x = 1$, $y = 2 \pmod 4$, and $N = \langle y \rangle$
satisfies every hypothesis of Proposition 2 with $q = 2 \ne 4$, $t = 2$, and $\mu(X) = X + 1$, yet
$G' = 1 \not\cong C_2$ and $G \cong C_4$ is not isomorphic to the split extension
$C_2 \rtimes C_2 \cong C_2 \times C_2$. -/
theorem erratum_prop_Schur_plus_q_eq_two :
    let G := Multiplicative (ZMod 4)
    let x : G := Multiplicative.ofAdd 1
    let y : G := Multiplicative.ofAdd 2
    let N := Subgroup.zpowers (y ^ (2 ^ 1 - 1))
    let μ : Polynomial (ZMod 2) := Polynomial.X + 1
    ∃ hμ : IsMonicPrimitivePoly 2 1 μ,
      Subgroup.closure ({x, y} : Set G) = ⊤ ∧
      orderOf y = (2 ^ 1 - 1) * 2 ∧
      N ≤ Subgroup.center G ∧
      (∃ e : (G ⧸ N) ≃* PresentedGroup (simpleRelators 2 1 μ),
        e (QuotientGroup.mk x) = PresentedGroup.of 0 ∧
        e (QuotientGroup.mk y) = PresentedGroup.of 1) ∧
      2 ^ 1 ≠ 4 ∧
      commutator G = ⊥ ∧
      IsEmpty (commutator G ≃* Multiplicative (Fin 1 → ZMod 2)) ∧
      IsEmpty (G ≃* Multiplicative (Fin 1 → ZMod 2) ⋊[companionAction (p := 2) (k := 1) (t := 2)
        le_rfl (by decide) hμ] Multiplicative (ZMod ((2 ^ 1 - 1) * 2))) := by
  classical
  let G := Multiplicative (ZMod 4)
  let x : G := Multiplicative.ofAdd 1
  let y : G := Multiplicative.ofAdd 2
  let N := Subgroup.zpowers (y ^ (2 ^ 1 - 1))
  let μ : Polynomial (ZMod 2) := Polynomial.X + 1
  have hξ1 : orderOf (1 : (GaloisField 2 1)ˣ) = 2 ^ 1 - 1 := by simp
  have hmin1 : minpoly (ZMod 2) ((1 : (GaloisField 2 1)ˣ) : GaloisField 2 1) = μ := by
    have hmon : μ.Monic := Polynomial.monic_X_add_C 1
    have hirr : Irreducible μ := Polynomial.irreducible_of_degree_eq_one <| by
      change (Polynomial.X + Polynomial.C (1 : ZMod 2)).degree = 1
      exact Polynomial.degree_X_add_C 1
    have hroot : Polynomial.aeval ((1 : (GaloisField 2 1)ˣ) : GaloisField 2 1) μ = 0 := by
      simp [μ, CharTwo.add_self_eq_zero]
    exact (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
  have hμ : IsMonicPrimitivePoly 2 1 μ := hmin1 ▸ isMonicPrimitivePoly_minpoly le_rfl hξ1
  have hgen : Subgroup.closure ({x, y} : Set G) = ⊤ := by
    rw [eq_top_iff]; intro g _
    have hx : x ∈ Subgroup.closure ({x, y} : Set G) := Subgroup.subset_closure (by simp)
    have hgx : g = x ^ g.toAdd.val := Multiplicative.toAdd.injective <| by
      change g.toAdd = ((Multiplicative.ofAdd (1 : ZMod 4)) ^ g.toAdd.val).toAdd
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hgx]; exact pow_mem hx _
  have hy_ord : orderOf y = (2 ^ 1 - 1) * 2 := by
    rw [show (2 ^ 1 - 1) * 2 = 2 by decide, orderOf_eq_iff (by decide : 0 < 2)]
    refine ⟨by decide, fun m hm2 hm0 hpow ↦ ?_⟩
    interval_cases m
    exact absurd hpow (by decide)
  have hN_center : N ≤ Subgroup.center G := fun g _ ↦
    Subgroup.mem_center_iff.mpr fun h ↦ mul_comm h g
  let f : G →* TauCeti.AffineGroup (GaloisField 2 1) :=
    { toFun := fun g ↦ ⟨Multiplicative.ofAdd ((g.toAdd.val : GaloisField 2 1)), 1⟩
      map_one' := SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp)) rfl
      map_mul' := fun a b ↦ SemidirectProduct.ext (Multiplicative.toAdd.injective <| by
        simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd,
          TauCeti.affineAction_apply_toAdd, Units.val_one, one_mul]
        rw [show (a * b).toAdd = a.toAdd + b.toAdd from toAdd_mul a b, ZMod.val_add]
        have h2 : (2 : GaloisField 2 1) = 0 := CharP.cast_eq_zero (GaloisField 2 1) 2
        have h4 : ((4 : ℕ) : GaloisField 2 1) = 0 := by
          rw [show ((4 : ℕ) : GaloisField 2 1) = 2 * 2 by norm_num, h2, mul_zero]
        have hdiv := Nat.div_add_mod (a.toAdd.val + b.toAdd.val) 4
        have hcast := congrArg (Nat.cast (R := GaloisField 2 1)) hdiv
        rw [Nat.cast_add, Nat.cast_mul, h4, zero_mul, zero_add, Nat.cast_add] at hcast
        exact hcast) (by simp) }
  have hf_ker : f.ker = N := by
    ext g
    simp only [MonoidHom.mem_ker, N, pow_one, Subgroup.mem_zpowers_iff]
    constructor
    · intro h
      have h0 : (g.toAdd.val : GaloisField 2 1) = 0 :=
        congrArg (fun z : TauCeti.AffineGroup (GaloisField 2 1) ↦ z.left.toAdd) h
      have h2dvd : 2 ∣ g.toAdd.val := (CharP.cast_eq_zero_iff (GaloisField 2 1) 2 _).mp h0
      obtain ⟨a, ha⟩ : ∃ a : ZMod 4, g = Multiplicative.ofAdd a := ⟨g.toAdd, rfl⟩
      rw [ha, toAdd_ofAdd] at h2dvd
      rw [ha]
      fin_cases a
      · exact ⟨0, by decide⟩
      · exact absurd h2dvd (by decide)
      · exact ⟨1, by decide⟩
      · exact absurd h2dvd (by decide)
    · rintro ⟨m, rfl⟩
      have hfy : f y = 1 := SemidirectProduct.ext (Multiplicative.toAdd.injective <| by
        change ((2 : ZMod 4).val : GaloisField 2 1) = 0
        rw [show (2 : ZMod 4).val = 2 by decide]; exact CharP.cast_eq_zero _ 2) rfl
      rw [show (2 - 1 : ℕ) = 1 by decide, pow_one, map_zpow, hfy, one_zpow]
  have hf_surj : Function.Surjective f := fun g ↦ by
    have hsub : Subsingleton (GaloisField 2 1)ˣ := Finite.card_le_one_iff_subsingleton.mp <| by
      rw [Nat.card_units, GaloisField.card 2 1 one_ne_zero]; decide
    have hg_r : g.right = 1 := Subsingleton.elim _ _
    let e2 := GaloisField.equivZmodP 2
    obtain ⟨a, ha⟩ : ∃ a : ZMod 2, e2 g.left.toAdd = a := ⟨_, rfl⟩
    have hvals : g.left.toAdd = 0 ∨ g.left.toAdd = 1 := by
      fin_cases a
      · left; exact e2.injective (ha.trans (map_zero e2).symm)
      · right; exact e2.injective (ha.trans (map_one e2).symm)
    rcases hvals with h0 | h1
    · exact ⟨1, SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp [f, h0])) hg_r.symm⟩
    · exact ⟨x, SemidirectProduct.ext (Multiplicative.toAdd.injective (by
        change ((1 : ZMod 4).val : GaloisField 2 1) = g.left.toAdd
        rw [show (1 : ZMod 4).val = 1 by decide, Nat.cast_one, h1])) hg_r.symm⟩
  let eQ : (G ⧸ N) ≃* TauCeti.AffineGroup (GaloisField 2 1) :=
    (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
  have heQ_mk : ∀ g : G, eQ (QuotientGroup.mk g) = f g := fun _ ↦ rfl
  have hnc : Subgroup.normalClosure (simpleRelators 2 1 μ) =
      Subgroup.normalClosure (simpleRelators 2 1
        (minpoly (ZMod 2) ((1 : (GaloisField 2 1)ˣ) : GaloisField 2 1))) :=
    congrArg (fun ν ↦ Subgroup.normalClosure (simpleRelators 2 1 ν)) hmin1.symm
  let ePres : PresentedGroup (simpleRelators 2 1 μ) ≃* TauCeti.AffineGroup (GaloisField 2 1) :=
    (QuotientGroup.quotientMulEquivOfEq hnc).trans (simplePresEquivAffine le_rfl hξ1)
  let e : (G ⧸ N) ≃* PresentedGroup (simpleRelators 2 1 μ) := eQ.trans ePres.symm
  have hex : e (QuotientGroup.mk x) = PresentedGroup.of 0 := ePres.injective <| by
    change ePres (ePres.symm (eQ (QuotientGroup.mk x))) = ePres (PresentedGroup.of 0)
    rw [MulEquiv.apply_symm_apply, heQ_mk]
    have h1 : ePres (PresentedGroup.of 0) = affineU (1 : (GaloisField 2 1)ˣ) :=
      simplePresEquivAffine_of_zero (p := 2) (k := 1) le_rfl hξ1
    rw [h1]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (Units.ext ?_)
    · change ((1 : ZMod 4).val : GaloisField 2 1) = 1
      rw [show (1 : ZMod 4).val = 1 by decide, Nat.cast_one]
    · simp [f, affineU_eq, CharTwo.neg_eq]
  have hey : e (QuotientGroup.mk y) = PresentedGroup.of 1 := ePres.injective <| by
    change ePres (ePres.symm (eQ (QuotientGroup.mk y))) = ePres (PresentedGroup.of 1)
    rw [MulEquiv.apply_symm_apply, heQ_mk]
    have h1 : ePres (PresentedGroup.of 1) = affineV (1 : (GaloisField 2 1)ˣ) :=
      simplePresEquivAffine_of_one (p := 2) (k := 1) le_rfl hξ1
    rw [h1]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (by simp [f, affineV_eq])
    change ((2 : ZMod 4).val : GaloisField 2 1) = 0
    rw [show (2 : ZMod 4).val = 2 by decide]; exact CharP.cast_eq_zero _ 2
  have hcomm : commutator G = ⊥ := by
    rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
    intro a _ b _; rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]; exact mul_comm a b
  have hempty_comm : IsEmpty (commutator G ≃* Multiplicative (Fin 1 → ZMod 2)) := ⟨fun φ ↦ by
    have hc := Nat.card_congr φ.toEquiv
    rw [hcomm, Nat.card_unique, Nat.card_congr Multiplicative.toAdd, Nat.card_pi] at hc
    simp at hc⟩
  have hempty_sdp : IsEmpty (G ≃* Multiplicative (Fin 1 → ZMod 2) ⋊[companionAction (p := 2)
      (k := 1) (t := 2) le_rfl (by decide) hμ] Multiplicative (ZMod ((2 ^ 1 - 1) * 2))) :=
    ⟨fun φ ↦ by
      have hA1 : companionTranspose 1 μ = 1 := by
        have h := (companionTranspose_pow_order_eq_one (p := 2) (k := 1) le_rfl hμ).1
        simpa using h
      have htriv : ∀ (z : Multiplicative (ZMod ((2 ^ 1 - 1) * 2)))
          (v : Multiplicative (Fin 1 → ZMod 2)),
          companionAction (p := 2) (k := 1) (t := 2) le_rfl (by decide) hμ z v = v := fun z v ↦ by
        apply Multiplicative.toAdd.injective
        have hz : z = Multiplicative.ofAdd (z.toAdd.val : ZMod ((2 ^ 1 - 1) * 2)) :=
          Multiplicative.toAdd.injective (by simp)
        have hact := companionAction_apply_toAdd (p := 2) (k := 1) (t := 2) le_rfl (by decide)
          hμ z.toAdd.val v.toAdd
        rw [← hz, hA1, one_pow, Matrix.one_mulVec] at hact
        exact hact
      have hsq1 : (φ x) ^ 2 = 1 := by
        rcases φ x with ⟨a, b⟩
        rw [sq]
        refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
          (Multiplicative.toAdd.injective ?_)
        · simp only [SemidirectProduct.mul_left, htriv, toAdd_mul, SemidirectProduct.one_left,
            toAdd_one]
          ext i; exact CharTwo.add_self_eq_zero (a.toAdd i)
        · simp only [SemidirectProduct.mul_right, toAdd_mul, SemidirectProduct.one_right,
            toAdd_one]
          exact CharTwo.add_self_eq_zero b.toAdd
      have hx2 : x ^ 2 = 1 := φ.injective (by rw [map_pow, hsq1, map_one])
      exact absurd hx2 (by decide)⟩
  exact ⟨hμ, hgen, hy_ord, hN_center, ⟨e, hex, hey⟩, by decide, hcomm, hempty_comm, hempty_sdp⟩

end CompanionSplitExtension

/-! ### Section 4: James–Jones (1985) Classification of Simple Complete Maps -/

section JamesJones

/-- Canonical orientably-regular embedding of the simple complete graph $K_{p^k}$ associated to a
primitive unit $\xi \in \mathbb{F}_{p^k}^\times$, realized as the Cayley map on
`TauCeti.AffineGroup (GaloisField p k)` with vertex rotation `affineV ξ` and edge involution
`affineU ξ * affineV ξ`. -/
noncomputable def simpleCompleteMap (p k : ℕ) [Fact p.Prime] (ξ : (GaloisField p k)ˣ) :
    PaperLib.RibbonGraph.{0} :=
  @RibbonGraph.cayleyMap (TauCeti.AffineGroup (GaloisField p k)) _
    (Fintype.ofFinite _) (Classical.decEq _)
    (affineV ξ) (affineU ξ * affineV ξ)
    (affineU_mul_affineV_ne_one ξ) (affineU_mul_affineV_sq ξ)

private lemma closure_affineV_edgeInv_eq_top {p k : ℕ} [Fact p.Prime]
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    Subgroup.closure {affineV ξ, affineU ξ * affineV ξ} = ⊤ := by
  rw [eq_top_iff, ← closure_affineU_affineV_eq_top hξ, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · have h : affineU ξ = (affineU ξ * affineV ξ) * (affineV ξ)⁻¹ := by group
    rw [h]
    exact mul_mem (Subgroup.subset_closure (by simp)) (inv_mem (Subgroup.subset_closure (by simp)))
  · exact Subgroup.subset_closure (by simp)

/-- For every primitive unit $\xi \in \mathbb{F}_{p^k}^\times$ ($k \ge 1$),
`simpleCompleteMap p k ξ` is an orientably-regular embedding of the simple complete graph
$K_{p^k}$. -/
theorem isOrientablyRegularCompleteMultigraph_simpleCompleteMap {p k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    IsOrientablyRegularCompleteMultigraph (simpleCompleteMap p k ξ) (p ^ k) 1 := by
  let _ : Fintype (TauCeti.AffineGroup (GaloisField p k)) := Fintype.ofFinite _
  let _ : DecidableEq (TauCeti.AffineGroup (GaloisField p k)) := Classical.decEq _
  dsimp only [simpleCompleteMap]
  have hge2 : 2 ≤ p ^ k := prime_pow_ge_two_sp (p := p) hk
  have hgen := closure_affineV_edgeInv_eq_top hξ
  have hcard : Nat.card (TauCeti.AffineGroup (GaloisField p k)) = p ^ k * (p ^ k - 1) * 1 := by
    rw [TauCeti.card_affineGroup, GaloisField.card p k (by omega), mul_one]
  have hord : orderOf (affineV ξ) = (p ^ k - 1) * 1 := by rw [orderOf_affineV hξ, mul_one]
  have hN : (Subgroup.zpowers (affineV ξ ^ (p ^ k - 1))).Normal := by
    rw [← orderOf_affineV hξ, pow_orderOf_eq_one, Subgroup.zpowers_one_eq_bot]; infer_instance
  have hlin : Subgroup.zpowers (affineV ξ) ≤ TauCeti.affineLinearSubgroup (GaloisField p k) := by
    rw [Subgroup.zpowers_le, TauCeti.mem_affineLinearSubgroup_iff, affineV_eq]; rfl
  have hz_not : affineU ξ * affineV ξ ∉ Subgroup.zpowers (affineV ξ) := fun hmem ↦ by
    have h0 := (TauCeti.mem_affineLinearSubgroup_iff _).mp (hlin hmem)
    rw [affineU_mul_affineV] at h0; simp at h0
  refine isOrientablyRegularCompleteMultigraph_cayleyMap_of_cosets
    (affineU_mul_affineV_ne_one ξ) (affineU_mul_affineV_sq ξ) hgen hge2 le_rfl hcard hord hN hz_not
    fun m₁ m₂ hm₁ hm₂ hmem ↦ ?_
  have h0 := (TauCeti.mem_affineLinearSubgroup_iff _).mp (hlin hmem)
  have hpow : ∀ m : ℕ, (affineV ξ ^ m * (affineU ξ * affineV ξ)).left.toAdd =
      (ξ : GaloisField p k) ^ m := fun m ↦ by
    have hvpow : affineV ξ ^ m = ⟨1, ξ ^ m⟩ := by
      rw [affineV_eq]
      change (SemidirectProduct.inr ξ : TauCeti.AffineGroup (GaloisField p k)) ^ m =
        SemidirectProduct.inr (ξ ^ m)
      rw [← map_pow]
    rw [hvpow, affineU_mul_affineV]
    simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_one, toAdd_ofAdd,
      TauCeti.affineAction_apply_toAdd, zero_add, Units.val_pow_eq_pow_val, mul_one]
  have heq_left : (affineV ξ ^ m₁ * (affineU ξ * affineV ξ)).left.toAdd =
      (affineV ξ ^ m₂ * (affineU ξ * affineV ξ)).left.toAdd := by
    set a := affineV ξ ^ m₁ * (affineU ξ * affineV ξ)
    set b := affineV ξ ^ m₂ * (affineU ξ * affineV ξ)
    have hmul : a * (a⁻¹ * b) = b := mul_inv_cancel_left a b
    have hleft := congrArg (fun g : TauCeti.AffineGroup (GaloisField p k) ↦ g.left.toAdd) hmul
    rw [SemidirectProduct.mul_left, toAdd_mul, TauCeti.affineAction_apply_toAdd, h0, mul_zero,
      add_zero] at hleft
    exact hleft
  rw [hpow m₁, hpow m₂] at heq_left
  exact pow_injOn_Iio_orderOf (hξ.symm ▸ hm₁) (hξ.symm ▸ hm₂)
    (Units.ext (by simpa [Units.val_pow_eq_pow_val] using heq_left))

/-- `simpleCompleteMap p k ξ` has Schläfli type `{expectedFaceLen (p ^ k), p ^ k - 1}`. -/
theorem schlafliType_simpleCompleteMap {p k : ℕ} [Fact p.Prime] {ξ : (GaloisField p k)ˣ}
    (hξ : orderOf ξ = p ^ k - 1) :
    SchlafliType (simpleCompleteMap p k ξ) (expectedFaceLen (p ^ k)) (p ^ k - 1) := by
  let _ : Fintype (TauCeti.AffineGroup (GaloisField p k)) := Fintype.ofFinite _
  let _ : DecidableEq (TauCeti.AffineGroup (GaloisField p k)) := Classical.decEq _
  dsimp only [simpleCompleteMap]
  have hgen := closure_affineV_edgeInv_eq_top hξ
  let M := RibbonGraph.cayleyMap (affineV ξ) (affineU ξ * affineV ξ)
    (affineU_mul_affineV_ne_one ξ) (affineU_mul_affineV_sq ξ)
  have hM : M.IsRegular := RibbonGraph.isRegular_cayleyMap _ _ _ _ hgen
  let e := RibbonGraph.autMulEquivCayleyMap (affineV ξ) (affineU ξ * affineV ξ)
    (affineU_mul_affineV_ne_one ξ) (affineU_mul_affineV_sq ξ) hgen
  have hord_f : orderOf (M.faceGen hM (1 : TauCeti.AffineGroup (GaloisField p k))) =
      expectedFaceLen (p ^ k) := by
    rw [← MulEquiv.orderOf_eq e, RibbonGraph.autMulEquivCayleyMap_faceGen, mul_inv_cancel_right,
      orderOf_affineU hξ]
  have hord_v : orderOf (M.vertexGen hM (1 : TauCeti.AffineGroup (GaloisField p k))) =
      p ^ k - 1 := by
    rw [← MulEquiv.orderOf_eq e, RibbonGraph.autMulEquivCayleyMap_vertexGen, orderOf_affineV hξ]
  simpa [M, hord_f, hord_v] using
    schlafliType_of_isRegular hM (1 : TauCeti.AffineGroup (GaloisField p k))

/-- Two canonical simple complete maps `simpleCompleteMap p k ξ₁` and `simpleCompleteMap p k ξ₂`
are isomorphic if and only if $\xi_1$ and $\xi_2$ have the same minimal polynomial over
$\mathbb{F}_p$. -/
theorem simpleCompleteMap_iso_iff {p k : ℕ} [Fact p.Prime] {ξ₁ ξ₂ : (GaloisField p k)ˣ}
    (hξ₁ : orderOf ξ₁ = p ^ k - 1) (hξ₂ : orderOf ξ₂ = p ^ k - 1) :
    Nonempty ((simpleCompleteMap p k ξ₁).Iso (simpleCompleteMap p k ξ₂)) ↔
      minpoly (ZMod p) (ξ₁ : GaloisField p k) = minpoly (ZMod p) (ξ₂ : GaloisField p k) := by
  let _ : Fintype (TauCeti.AffineGroup (GaloisField p k)) := Fintype.ofFinite _
  let _ : DecidableEq (TauCeti.AffineGroup (GaloisField p k)) := Classical.decEq _
  dsimp only [simpleCompleteMap]
  rw [cayleyMap_iso_iff_face_vertex _ _ (closure_affineV_edgeInv_eq_top hξ₁) _ _,
    mul_inv_cancel_right, mul_inv_cancel_right]
  exact exists_mulAut_affine_iff_minpoly_eq hξ₁ hξ₂

private lemma isTISubgroup_zpowers_vertexGen {M : RibbonGraph.{u}} {r : ℕ}
    (hM : IsOrientablyRegularCompleteMultigraph M r 1) (d₀ : M.D) :
    TauCeti.IsTISubgroup (Subgroup.zpowers (M.vertexGen hM.1 d₀)) := by
  rw [TauCeti.isTISubgroup_iff]
  intro g x hg hx hgx
  let v₀ := M.vertexOf d₀
  let v₁ := autVertexAct M g⁻¹ v₀
  have hv₀₁ : v₀ ≠ v₁ := fun heq ↦ hg <| by
    have hginv : g⁻¹ ∈ Subgroup.zpowers (M.vertexGen hM.1 d₀) :=
      (autVertexAct_eq_self_iff_mem_zpowers hM.1 d₀ g⁻¹).mp heq.symm
    exact inv_inv g ▸ inv_mem hginv
  have hx0 : autVertexAct M x v₀ = v₀ :=
    (autVertexAct_eq_self_iff_mem_zpowers hM.1 d₀ x).mpr hx
  have hx1 : autVertexAct M x v₁ = v₁ := by
    have h1 : autVertexAct M (g * x * g⁻¹) v₀ = v₀ :=
      (autVertexAct_eq_self_iff_mem_zpowers hM.1 d₀ _).mpr hgx
    have h2 := congrArg (autVertexAct M g⁻¹) h1
    rw [← autVertexAct_mul, show g⁻¹ * (g * x * g⁻¹) = x * g⁻¹ by group, autVertexAct_mul] at h2
    exact h2
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (hM.2.2.2 v₀ v₁ hv₀₁)
  have hd_mem : d ∈ Finset.univ.filter fun d' : M.D ↦
      M.vertexOf d' = v₀ ∧ M.vertexOf (M.edgeRev d') = v₁ := hd ▸ Finset.mem_singleton_self d
  have hdv := (Finset.mem_filter.mp hd_mem).2
  have hxd_mem : x.dart d ∈ ({d} : Finset M.D) := hd ▸ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,
     by rw [← autVertexAct_vertexOf, hdv.1, hx0],
     by rw [← x.map_edgeRev, ← autVertexAct_vertexOf, hdv.2, hx1]⟩
  exact hM.1.isConnected.aut_eq_one_of_dart_apply_eq (Finset.mem_singleton.mp hxd_mem)

/-- **James–Jones (1985), prime-power order**: if the simple complete graph $K_r$ ($r \ge 2$)
admits an orientably-regular embedding, then $r = p^k$ is a prime power with $k \ge 1$. -/
theorem james_jones_primePow {M : RibbonGraph.{u}} {r : ℕ} (hr : 2 ≤ r)
    (hM : IsOrientablyRegularCompleteMultigraph M r 1) :
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ r = p ^ k := by
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  have hy : orderOf (M.vertexGen hM.1 d₀) = r - 1 := by
    simpa using orderOf_vertexGen_eq_of_completeMultigraph hM d₀
  have hcard : Nat.card M.Aut = r * (r - 1) := by
    simpa using card_aut_eq_of_completeMultigraph hM
  exact frobenius_cyclic_complement_isPrimePow hr hy hcard (isTISubgroup_zpowers_vertexGen hM d₀)

private lemma exists_affine_equiv_of_simpleCompleteMap {M : RibbonGraph.{u}} {p k : ℕ}
    [Fact p.Prime] (hk : 1 ≤ k) (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) 1)
    (d₀ : M.D) :
    ∃ (ξ : (GaloisField p k)ˣ) (φ : M.Aut ≃* TauCeti.AffineGroup (GaloisField p k)),
      orderOf ξ = p ^ k - 1 ∧
      φ (M.vertexGen hM.1 d₀) = affineV ξ ∧
      φ (M.edgeInv hM.1 d₀) = affineU ξ * affineV ξ ∧
      φ (M.faceGen hM.1 d₀) = affineU ξ := by
  have hy : orderOf (M.vertexGen hM.1 d₀) = p ^ k - 1 := by
    simpa using orderOf_vertexGen_eq_of_completeMultigraph hM d₀
  have hcard : Nat.card M.Aut = p ^ k * (p ^ k - 1) := by
    simpa using card_aut_eq_of_completeMultigraph hM
  have hzH : M.edgeInv hM.1 d₀ ∉ Subgroup.zpowers (M.vertexGen hM.1 d₀) := fun hmem ↦ by
    have hfix := (autVertexAct_eq_self_iff_mem_zpowers hM.1 d₀ _).mpr hmem
    rw [autVertexAct_vertexOf, RibbonGraph.edgeInv_dart_apply] at hfix
    exact hM.2.2.1 d₀ hfix.symm
  obtain ⟨ξ, φ, hξ, hφy, hφz, hφzy⟩ := frobenius_cyclic_complement_affine_with_involution hk hy
    hcard (isTISubgroup_zpowers_vertexGen hM d₀) (M.edgeInv_sq hM.1 d₀) hzH
  have hface : M.edgeInv hM.1 d₀ * (M.vertexGen hM.1 d₀)⁻¹ = M.faceGen hM.1 d₀ := by
    rw [M.edgeInv_eq_faceGen_mul_vertexGen hM.1 d₀, mul_inv_cancel_right]
  exact ⟨ξ, φ, hξ, hφy, hφz, hface ▸ hφzy⟩

/-- **James–Jones (1985), affine classification**: every orientably-regular embedding of
$K_{p^k}$ ($k \ge 1$) is isomorphic to `simpleCompleteMap p k ξ` for some primitive unit
$\xi \in \mathbb{F}_{p^k}^\times$. -/
theorem james_jones_exists_iso_simpleCompleteMap {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {M : RibbonGraph.{0}} (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) 1) :
    ∃ ξ : (GaloisField p k)ˣ, orderOf ξ = p ^ k - 1 ∧
      Nonempty (M.Iso (simpleCompleteMap p k ξ)) := by
  let _ : DecidableEq M.Aut := Classical.decEq M.Aut
  let _ : Fintype (TauCeti.AffineGroup (GaloisField p k)) := Fintype.ofFinite _
  let _ : DecidableEq (TauCeti.AffineGroup (GaloisField p k)) := Classical.decEq _
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  obtain ⟨ξ, φ, hξ, hφy, hφz, _⟩ := exists_affine_equiv_of_simpleCompleteMap hk hM d₀
  refine ⟨ξ, hξ, ?_⟩
  have hiso : Nonempty ((RibbonGraph.cayleyMap (M.vertexGen hM.1 d₀) (M.edgeInv hM.1 d₀)
      (M.edgeInv_ne_one hM.1 d₀) (M.edgeInv_sq hM.1 d₀)).Iso (simpleCompleteMap p k ξ)) := by
    dsimp only [simpleCompleteMap]
    exact (cayleyMap_iso_iff _ _ (M.closure_vertexGen_edgeInv_eq_top hM.1 d₀) _ _).mpr
      ⟨φ, hφy, hφz⟩
  obtain ⟨g⟩ := hiso
  exact ⟨(isoCayleyMap hM.1 d₀).trans g⟩

/-- **James–Jones (1985), bijection with monic primitive polynomials**: isomorphism classes of
orientably-regular embeddings of $K_{p^k}$ ($k \ge 1$) are in explicit bijection with monic
primitive polynomials of degree $k$ over $\mathbb{F}_p$. -/
noncomputable def james_jones_equiv_primitivePoly (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    CompleteMultigraphMapClass (p ^ k) 1 ≃
      { μ : Polynomial (ZMod p) // IsMonicPrimitivePoly p k μ } := by
  let fromPoly : { μ : Polynomial (ZMod p) // IsMonicPrimitivePoly p k μ } →
      CompleteMultigraphMapClass (p ^ k) 1 := fun ⟨_, hμ⟩ ↦
    let h := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ
    Quotient.mk (CompleteMapSetoid (p ^ k) 1)
      ⟨simpleCompleteMap p k h.choose,
        isOrientablyRegularCompleteMultigraph_simpleCompleteMap hk h.choose_spec.1⟩
  have hbij : Function.Bijective fromPoly := by
    refine ⟨fun ⟨μ₁, hμ₁⟩ ⟨μ₂, hμ₂⟩ heq ↦ ?_, fun q ↦ ?_⟩
    · have h₁ := ((isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ₁).choose_spec
      have h₂ := ((isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ₂).choose_spec
      have hiso := (completeMultigraphMapClass_eq_iff _ _).mp heq
      have hmin := (simpleCompleteMap_iso_iff h₁.1 h₂.1).mp hiso
      exact Subtype.ext (h₁.2.symm.trans (hmin.trans h₂.2))
    · obtain ⟨⟨M, hM⟩, rfl⟩ := Quotient.exists_rep q
      obtain ⟨ξ, hξ, ⟨isoM⟩⟩ := james_jones_exists_iso_simpleCompleteMap hk hM
      let μ := minpoly (ZMod p) (ξ : GaloisField p k)
      have hμ := isMonicPrimitivePoly_minpoly hk hξ
      refine ⟨⟨μ, hμ⟩, (completeMultigraphMapClass_eq_iff _ _).mpr ?_⟩
      have hspec := ((isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ).choose_spec
      obtain ⟨isoS⟩ := (simpleCompleteMap_iso_iff hspec.1 hξ).mpr hspec.2
      exact ⟨isoS.trans isoM.symm⟩
  exact (Equiv.ofBijective fromPoly hbij).symm

/-- `james_jones_equiv_primitivePoly` sends the class of `simpleCompleteMap p k ξ` to the minimal
polynomial of $\xi$ over $\mathbb{F}_p$. -/
@[simp]
theorem james_jones_equiv_primitivePoly_simpleCompleteMap {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    (james_jones_equiv_primitivePoly p k hk
      (Quotient.mk (CompleteMapSetoid (p ^ k) 1)
        ⟨simpleCompleteMap p k ξ,
          isOrientablyRegularCompleteMultigraph_simpleCompleteMap hk hξ⟩)).val =
      minpoly (ZMod p) (ξ : GaloisField p k) := by
  have hμ := isMonicPrimitivePoly_minpoly hk hξ
  suffices james_jones_equiv_primitivePoly p k hk
      (Quotient.mk (CompleteMapSetoid (p ^ k) 1)
        ⟨simpleCompleteMap p k ξ,
          isOrientablyRegularCompleteMultigraph_simpleCompleteMap hk hξ⟩) =
      ⟨minpoly (ZMod p) (ξ : GaloisField p k), hμ⟩ by
    exact congrArg Subtype.val this
  rw [← Equiv.eq_symm_apply]
  refine (completeMultigraphMapClass_eq_iff _ _).mpr ?_
  have hspec := ((isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ).choose_spec
  exact (simpleCompleteMap_iso_iff hξ hspec.1).mpr hspec.2.symm

/-- **James–Jones (1985), enumeration**: the number of pairwise non-isomorphic orientably-regular
embeddings of $K_{p^k}$ ($k \ge 1$) equals $\varphi(p^k - 1) / k$. -/
theorem james_jones_card (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    Nat.card (CompleteMultigraphMapClass (p ^ k) 1) = Nat.totient (p ^ k - 1) / k := by
  rw [Nat.card_congr (james_jones_equiv_primitivePoly p k hk), card_isMonicPrimitivePoly p k hk]

/-- **James–Jones (1985), chirality for $q \ge 5$**: every orientably-regular embedding of
$K_{p^k}$ with $p^k \ge 5$ is chiral (not reflexible). -/
theorem james_jones_chiral_of_five_le {M : RibbonGraph.{u}} {p k : ℕ} [Fact p.Prime]
    (hq : 5 ≤ p ^ k) (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) 1) :
    ¬ M.IsReflexible := by
  have hk : 1 ≤ k := by
    by_contra hlt; have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hq; omega
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  obtain ⟨ξ, φ, hξ, hφy, _, hφx⟩ := exists_affine_equiv_of_simpleCompleteMap hk hM d₀
  intro href
  obtain ⟨ψ, hψx, hψy⟩ := (M.isReflexible_iff_exists_mulAut_inv_pair hM.1 d₀).mp href
  refine not_exists_mulAut_inv_affine hq hξ ⟨(φ.symm.trans ψ).trans φ, ?_, ?_⟩
  · change φ (ψ (φ.symm (affineU ξ))) = (affineU ξ)⁻¹
    rw [← hφx, MulEquiv.symm_apply_apply, hψx, map_inv]
  · change φ (ψ (φ.symm (affineV ξ))) = (affineV ξ)⁻¹
    rw [← hφy, MulEquiv.symm_apply_apply, hψy, map_inv]

/-- **James–Jones (1985), self-duality for $q > 4$**: an orientably-regular embedding of $K_{p^k}$
with $p^k > 4$ is self-dual if and only if $p^k = 5$ or $p^k = 9$. -/
theorem james_jones_selfDual_iff_of_four_lt {M : RibbonGraph.{u}} {p k : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) (hM : IsOrientablyRegularCompleteMultigraph M (p ^ k) 1) :
    IsSelfDual M ↔ p ^ k = 5 ∨ p ^ k = 9 := by
  have hk : 1 ≤ k := by
    by_contra hlt; have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hq; omega
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hM.1.isConnected).1
  obtain ⟨ξ, φ, hξ, hφy, _, hφx⟩ := exists_affine_equiv_of_simpleCompleteMap hk hM d₀
  rw [isSelfDual_iff_exists_mulAut_swap hM.1 d₀, ← exists_mulAut_swap_affine_iff hq hξ]
  refine ⟨fun ⟨ψ, hψx, hψy⟩ ↦ ⟨(φ.symm.trans ψ).trans φ, ?_, ?_⟩,
    fun ⟨θ, hθu, hθv⟩ ↦ ⟨(φ.trans θ).trans φ.symm, ?_, ?_⟩⟩
  · change φ (ψ (φ.symm (affineU ξ))) = affineV ξ
    rw [← hφx, MulEquiv.symm_apply_apply, hψx, hφy]
  · change φ (ψ (φ.symm (affineV ξ))) = affineU ξ
    rw [← hφy, MulEquiv.symm_apply_apply, hψy, hφx]
  · change φ.symm (θ (φ (M.faceGen hM.1 d₀))) = M.vertexGen hM.1 d₀
    rw [hφx, hθu, ← hφy, MulEquiv.symm_apply_apply]
  · change φ.symm (θ (φ (M.vertexGen hM.1 d₀))) = M.faceGen hM.1 d₀
    rw [hφy, hθv, ← hφx, MulEquiv.symm_apply_apply]

/-- **James–Jones (1985), single Wilson orbit**: any two orientably-regular embeddings of $K_{p^k}$
($k \ge 1$) lie in the same orbit under the Wilson rotational-power operator. -/
theorem james_jones_wilson_single_orbit {M₁ M₂ : RibbonGraph.{u}} {p k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k)
    (hM₁ : IsOrientablyRegularCompleteMultigraph M₁ (p ^ k) 1)
    (hM₂ : IsOrientablyRegularCompleteMultigraph M₂ (p ^ k) 1) :
    ∃ j : ℕ, Nat.Coprime j (p ^ k - 1) ∧ Nonempty ((rotPower M₁ j).Iso M₂) := by
  classical
  have hge2 : 2 ≤ p ^ k := prime_pow_ge_two_sp (p := p) hk
  obtain ⟨d₁⟩ := (M₁.isConnected_iff.mp hM₁.1.isConnected).1
  obtain ⟨d₂⟩ := (M₂.isConnected_iff.mp hM₂.1.isConnected).1
  obtain ⟨ξ₁, φ₁, hξ₁, hφ₁y, hφ₁z, _⟩ := exists_affine_equiv_of_simpleCompleteMap hk hM₁ d₁
  obtain ⟨ξ₂, φ₂, hξ₂, hφ₂y, hφ₂z, _⟩ := exists_affine_equiv_of_simpleCompleteMap hk hM₂ d₂
  have htop : Subgroup.zpowers ξ₁ = ⊤ := Subgroup.eq_top_of_card_eq _ <| by
    rw [Nat.card_zpowers, hξ₁, Nat.card_units, GaloisField.card p k (by omega)]
  obtain ⟨j₀, hj₀⟩ := (mem_powers_iff_mem_zpowers (x := ξ₁) (y := ξ₂)).mpr
    (htop ▸ Subgroup.mem_top ξ₂)
  let j : ℕ := if j₀ = 0 then p ^ k - 1 else j₀
  have hj_pos : 0 < j := by dsimp only [j]; split_ifs <;> omega
  have hj_eq : ξ₁ ^ j = ξ₂ := by
    dsimp only [j]; split_ifs with h0
    · rw [← hξ₁, pow_orderOf_eq_one]; simpa [h0] using hj₀
    · exact hj₀
  have hcop : Nat.Coprime j (p ^ k - 1) := by
    have hdiv : (p ^ k - 1) / (p ^ k - 1).gcd j = p ^ k - 1 := by
      have h := orderOf_pow' ξ₁ hj_pos.ne'
      rw [hj_eq, hξ₁, hξ₂] at h
      exact h.symm
    have hmul : (p ^ k - 1) * (p ^ k - 1).gcd j = p ^ k - 1 := by
      have h := Nat.div_mul_cancel (Nat.gcd_dvd_left (p ^ k - 1) j)
      rwa [hdiv] at h
    have hgcd1 : (p ^ k - 1).gcd j = 1 :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < p ^ k - 1) (by simpa using hmul)
    exact (Nat.gcd_comm j (p ^ k - 1)).trans hgcd1
  let ψ : M₁.Aut ≃* M₂.Aut := φ₁.trans φ₂.symm
  have hψy : ψ (M₁.vertexGen hM₁.1 d₁ ^ j) = M₂.vertexGen hM₂.1 d₂ := φ₂.injective <| by
    change φ₂ (φ₂.symm (φ₁ (M₁.vertexGen hM₁.1 d₁ ^ j))) = φ₂ (M₂.vertexGen hM₂.1 d₂)
    rw [MulEquiv.apply_symm_apply, map_pow, hφ₁y, hφ₂y, affineV_eq, affineV_eq]
    change (SemidirectProduct.inr ξ₁ : TauCeti.AffineGroup (GaloisField p k)) ^ j =
      SemidirectProduct.inr ξ₂
    rw [← map_pow, hj_eq]
  have hψz : ψ (M₁.edgeInv hM₁.1 d₁) = M₂.edgeInv hM₂.1 d₂ := φ₂.injective <| by
    change φ₂ (φ₂.symm (φ₁ (M₁.edgeInv hM₁.1 d₁))) = φ₂ (M₂.edgeInv hM₂.1 d₂)
    rw [MulEquiv.apply_symm_apply, hφ₁z, hφ₂z, affineU_mul_affineV, affineU_mul_affineV]
  have hgen₁ : Subgroup.closure {M₁.vertexGen hM₁.1 d₁ ^ j, M₁.edgeInv hM₁.1 d₁} = ⊤ := by
    have hord₁ : orderOf (M₁.vertexGen hM₁.1 d₁) = p ^ k - 1 := by
      simpa using orderOf_vertexGen_eq_of_completeMultigraph hM₁ d₁
    rw [eq_top_iff, ← M₁.closure_vertexGen_edgeInv_eq_top hM₁.1 d₁, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · have hsub : Subgroup.zpowers (M₁.vertexGen hM₁.1 d₁ ^ j) =
          Subgroup.zpowers (M₁.vertexGen hM₁.1 d₁) := by
        refine Subgroup.eq_of_le_of_card_ge
          (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers _) j)) ?_
        rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow' _ hj_pos.ne', hord₁,
          Nat.gcd_comm, hcop.gcd_eq_one, Nat.div_one]
      exact (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
        (hsub.symm ▸ Subgroup.mem_zpowers _)
    · exact Subgroup.subset_closure (by simp)
  obtain ⟨isoC⟩ := (cayleyMap_iso_iff (M₁.edgeInv_ne_one hM₁.1 d₁) (M₁.edgeInv_sq hM₁.1 d₁)
    hgen₁ (M₂.edgeInv_ne_one hM₂.1 d₂) (M₂.edgeInv_sq hM₂.1 d₂)).mpr ⟨ψ, hψy, hψz⟩
  exact ⟨j, hcop, ⟨((rotPower_iso_cayleyMap hM₁.1 d₁ j).trans isoC).trans
    (isoCayleyMap hM₂.1 d₂).symm⟩⟩

end JamesJones

end Papers.arxiv_2311_09666
