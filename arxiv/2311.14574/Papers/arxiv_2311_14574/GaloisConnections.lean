module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bonatto, "Two Galois connections for
   left quasigroups", arXiv:2311.14574, https://arxiv.org/abs/2311.14574. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14574.Cayley
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases

/-!
# The Two Galois Connections, CDOs, CDSg, Examples, and Structural Equivalences

Formalization of Section 2 of Marco Bonatto's *Two Galois connections for left
quasigroups* (`arXiv:2311.14574`, `Galois_3.tex:490-800`), excluding Example `\ref{example 8,1}`
(in `Examples.lean`), together with standard-Lean-axioms refutations and sharp repairs for
Corollary `\ref{factor of FG 2}`, Theorem `\ref{CDSg vs CDOs}`, and Corollary `\ref{CDSg3}`.

## Main declarations

- `galoisConnection_orbit_disUpper`, `diagram_disUpper_quot`, `diagram_orbit_quot`: first Galois
  connection $(\mathcal{O}_*, \mathrm{Dis}^*)$ and diagrams `(2)`–`(3)` (`\ref{galois_connection}`).
- `HasCDOs`, `HasCDOs.orderIso`, `HasCDOs.isConnectedBy_dis`, `HasCDOs.quot`,
  `HasCDOs.of_surjective`: CDOs and closure under homomorphic images (`\ref{factor of FG 1}`).
- `IsSimple.admissible_eq_bot_or_top`, `IsSimple.hasCDOs_of_cayleyKernel_ne_top`,
  `IsSimple.mulEquiv_projTwo_of_cayleyKernel_eq_top`,
  `IsSimple.exists_prime_mulEquiv_affineLQ_of_cayleyKernel_eq_top`: simple left quasigroups.
- `NormalSubgroupLmlt`, `galoisConnection_disRel_cayleySetoid`, `admissibleMap`,
  `diagram_disRel_quot`, `diagram_cayleySetoid_quot`: second Galois connection
  $(\mathrm{Dis}_*, \mathrm{con}_*)$ and diagrams `(4)`–`(5)` (`\ref{galois_connection_2}`).
- `HasCDSg`, `HasCDSg.isFaithful`, `IsSimple.hasCDSg_of_isCayley_of_cayleyKernel_ne_top`,
  `IsSemiregular.hasCDSg_of_isSuperconnected_of_isIdempotent`: CDSg and `\ref{example of CDSg}`.
- `CounterEx6`, `refuted_factor_of_FG_2`, `NonFaithfulSimple3`,
  `cdsg_of_orbit_eq_cayley_and_disRel_eq_disUpper`,
  `isSharp_and_hasCDOs_of_orbit_eq_cayley_and_disRel_eq_disUpper`,
  `cdsg_vs_cdos_sharp_repair_tfae`, `refuted_cdsg_vs_cdos_i_imp_ii`,
  `refuted_cdsg_vs_cdos_i_imp_iii`, `refuted_cdsg_vs_cdos_ii_imp_i`,
  `refuted_cdsg_vs_cdos_ii_imp_iii`: sound implications, sharp repair, and disproofs for
  `\ref{factor of FG 2}` and `\ref{CDSg vs CDOs}`.
- `hasCDOs_iff_hasCDSg_of_isSuperconnected_of_isIdempotent`, `HasCDSg.hasCDOs_of_isMaltsevLQ`,
  `refuted_cdsg3_maltsev_cdos_imp_cdsg`,
  `hasCDOs_iff_hasCDSg_of_isMaltsevLQ_of_all_quot_isCayley`: `\ref{CDSg3}` (sound directions,
  refutation, and sharp repair).

## Formalization Notes

- `Galois_3.tex:638-640`: `CounterEx6` has CDSg while
  `Quot alphaProj ≃* ProjTwo` fails faithfulness and CDSg (`refuted_factor_of_FG_2`).
- `Galois_3.tex:717-744`: `(iii) → (i)` and `(iii) → (ii)` hold;
  `CounterEx6` refutes `(i) → (ii),(iii)` and `NonFaithfulSimple3` refutes `(ii) → (i),(iii)`.
  Requiring every quotient `Quot α` to be faithful restores equivalence
  (`cdsg_vs_cdos_sharp_repair_tfae`).
- `Galois_3.tex:779-798`: the superconnected idempotent equivalence and
  Mal'cev `(ii) → (i)` hold, while `NonFaithfulSimple3` refutes Mal'cev `(i) → (ii)`
  (`refuted_cdsg3_maltsev_cdos_imp_cdsg`); requiring quotient-Cayley restores equivalence.
-/

public section

universe u v

namespace Papers.arxiv_2311_14574

open FirstOrder FirstOrder.Language

/-! ### Transport of Congruences, Admissible Subgroups, and Properties along `MulEquiv` -/

section MulEquivTransport

private def conEquivOfMulEquiv {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) : Con Q₁ ≃o Con Q₂ where
  toFun α := α.comap (mulHomToLang e.symm.toMulHom)
  invFun β := β.comap (mulHomToLang e.toMulHom)
  left_inv α := Congruence.ext fun x y ↦ by
    change α (e.symm (e x)) (e.symm (e y)) ↔ α x y; simp
  right_inv β := Congruence.ext fun x y ↦ by
    change β (e (e.symm x)) (e (e.symm y)) ↔ β x y; simp
  map_rel_iff' {α₁ α₂} :=
    ⟨fun h x y hxy ↦ by
      have h' : α₂ (e.symm (e x)) (e.symm (e y)) :=
        h (show α₁ (e.symm (e x)) (e.symm (e y)) by simpa using hxy)
      simpa using h',
     fun h _ _ hxy ↦ h hxy⟩

@[simp]
private lemma conEquivOfMulEquiv_rel {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (α : Con Q₁) (x y : Q₂) :
    conEquivOfMulEquiv e α x y ↔ α (e.symm x) (e.symm y) := Iff.rfl

private def permConjMulEquiv {Q₁ : Type u} {Q₂ : Type v}
    (e : Q₁ ≃ Q₂) : Equiv.Perm Q₁ ≃* Equiv.Perm Q₂ where
  toFun p := e.symm.trans (p.trans e)
  invFun q := e.trans (q.trans e.symm)
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_mul' _ _ := by ext; simp

private lemma permConjMulEquiv_leftMulPerm {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (x : Q₁) :
    permConjMulEquiv e.toEquiv (LeftQuasigroup.leftMulPerm x) =
      LeftQuasigroup.leftMulPerm (e x) := by
  ext y; simp [permConjMulEquiv, e.map_mul]

private lemma permConjMulEquiv_mem_lmlt {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) {p : Equiv.Perm Q₁}
    (hp : p ∈ lmlt Q₁) : permConjMulEquiv e.toEquiv p ∈ lmlt Q₂ := by
  rw [lmlt_def] at hp
  induction hp using Subgroup.closure_induction with
  | mem _ hm =>
    rcases hm with ⟨x, rfl⟩; rw [permConjMulEquiv_leftMulPerm]; exact (leftMulGen (e x)).2
  | one => simp [map_one]
  | mul _ _ _ _ iha ihb => rw [map_mul]; exact (lmlt Q₂).mul_mem iha ihb
  | inv _ _ iha => rw [map_inv]; exact (lmlt Q₂).inv_mem iha

private def lmltEquivOfMulEquiv {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) : lmlt Q₁ ≃* lmlt Q₂ where
  toFun g := ⟨permConjMulEquiv e.toEquiv g.1, permConjMulEquiv_mem_lmlt e g.2⟩
  invFun h := ⟨permConjMulEquiv e.symm.toEquiv h.1, permConjMulEquiv_mem_lmlt e.symm h.2⟩
  left_inv _ := Subtype.ext (by ext; simp [permConjMulEquiv])
  right_inv _ := Subtype.ext (by ext; simp [permConjMulEquiv])
  map_mul' a b := Subtype.ext (map_mul (permConjMulEquiv e.toEquiv) a.1 b.1)

@[simp] private lemma lmltEquivOfMulEquiv_apply {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (g : lmlt Q₁) (y : Q₂) :
    (lmltEquivOfMulEquiv e g).1 y = e (g.1 (e.symm y)) := rfl

@[simp] private lemma lmltEquivOfMulEquiv_leftMulGen {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (x : Q₁) :
    lmltEquivOfMulEquiv e (leftMulGen x) = leftMulGen (e x) :=
  Subtype.ext (permConjMulEquiv_leftMulPerm e x)

private lemma lmltEquivOfMulEquiv_disRel {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (r : Q₁ → Q₁ → Prop) :
    (disRel r).map (lmltEquivOfMulEquiv e).toMonoidHom =
      disRel (fun y₁ y₂ : Q₂ ↦ r (e.symm y₁) (e.symm y₂)) := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap, disRel_def, Subgroup.closure_le]
    rintro _ ⟨k, x, y, hxy, rfl⟩
    change lmltEquivOfMulEquiv e (k * leftMulGen x * (leftMulGen y)⁻¹ * k⁻¹) ∈
      disRel (fun y₁ y₂ : Q₂ ↦ r (e.symm y₁) (e.symm y₂))
    simp only [map_mul, map_inv, lmltEquivOfMulEquiv_leftMulGen]
    exact mem_disRel_gen _ (by simpa using hxy)
  · rw [disRel_def, Subgroup.closure_le]
    rintro _ ⟨k', y₁, y₂, hy, rfl⟩; obtain ⟨k, rfl⟩ := (lmltEquivOfMulEquiv e).surjective k'
    exact ⟨k * leftMulGen (e.symm y₁) * (leftMulGen (e.symm y₂))⁻¹ * k⁻¹,
      mem_disRel_gen k hy, by simp [map_mul, map_inv]⟩

private lemma lmltEquivOfMulEquiv_dis {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) :
    (dis Q₁).map (lmltEquivOfMulEquiv e).toMonoidHom = dis Q₂ :=
  lmltEquivOfMulEquiv_disRel e (fun _ _ ↦ True)

private def admissibleMapOfMulEquiv {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (N : Admissible Q₁) :
    Admissible Q₂ where
  toSubgroup := N.toSubgroup.map (lmltEquivOfMulEquiv e).toMonoidHom
  normal' := ⟨fun _ ⟨u, hu, heq⟩ k ↦ by
    obtain ⟨k₀, rfl⟩ := (lmltEquivOfMulEquiv e).surjective k
    exact ⟨k₀ * u * k₀⁻¹, N.normal.conj_mem u hu k₀, by rw [← heq]; simp⟩⟩
  le_dis' := by rw [← lmltEquivOfMulEquiv_dis e]; exact Subgroup.map_mono N.le_dis
  orbit_le_cayley' := by
    rintro _ y₂ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨leftMulGen (g.1 (e.symm y₂)) * (leftMulGen (e.symm y₂))⁻¹,
      N.orbit_le_cayley ⟨g, hg, rfl⟩, by simp [map_mul, map_inv]⟩

private lemma admissibleMapOfMulEquiv_symm_comp {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (N : Admissible Q₁) :
    admissibleMapOfMulEquiv e.symm (admissibleMapOfMulEquiv e N) = N := by
  ext g; change g ∈ (N.toSubgroup.map (lmltEquivOfMulEquiv e).toMonoidHom).map
    (lmltEquivOfMulEquiv e.symm).toMonoidHom ↔ g ∈ N
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  refine ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ?_, fun hg ↦ ⟨_, ⟨g, hg, rfl⟩, by ext; simp⟩⟩
  rwa [← h, show lmltEquivOfMulEquiv e.symm (lmltEquivOfMulEquiv e u) = u from by ext; simp]

private def admissibleEquivOfMulEquiv {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) :
    Admissible Q₁ ≃o Admissible Q₂ where
  toFun := admissibleMapOfMulEquiv e
  invFun := admissibleMapOfMulEquiv e.symm
  left_inv := admissibleMapOfMulEquiv_symm_comp e
  right_inv := admissibleMapOfMulEquiv_symm_comp e.symm
  map_rel_iff' {N₁ N₂} :=
    ⟨fun h g hg ↦ by obtain ⟨u, hu, heq⟩ := h ⟨g, hg, rfl⟩
                     rwa [← (lmltEquivOfMulEquiv e).injective heq],
     fun h _ ⟨g, hg, heq⟩ ↦ ⟨g, h hg, heq⟩⟩

private lemma orbitCongruence_admissibleEquivOfMulEquiv {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (N : Admissible Q₁) :
    orbitCongruence (admissibleEquivOfMulEquiv e N) =
      conEquivOfMulEquiv e (orbitCongruence N) := by
  ext y₁ y₂; simp only [orbitCongruence_rel, conEquivOfMulEquiv_rel]
  refine ⟨fun ⟨_, ⟨g, hg, heq'⟩, heq⟩ ↦ ⟨g, hg, by rw [heq, ← heq']; simp⟩,
    fun ⟨g, hg, heq⟩ ↦ ⟨lmltEquivOfMulEquiv e g, ⟨g, hg, rfl⟩, by
      simpa [e.apply_symm_apply] using congrArg e heq⟩⟩

private lemma disUpperCon_conEquivOfMulEquiv {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (α : Con Q₁) :
    disUpperCon (conEquivOfMulEquiv e α) = admissibleEquivOfMulEquiv e (disUpperCon α) := by
  ext g'; obtain ⟨g, rfl⟩ := (lmltEquivOfMulEquiv e).surjective g'
  change (lmltEquivOfMulEquiv e g ∈ dis Q₂ ∧
      ∀ y : Q₂, α (e.symm (e (g.1 (e.symm y)))) (e.symm y)) ↔
    lmltEquivOfMulEquiv e g ∈ (disUpperCon α).toSubgroup.map
      (lmltEquivOfMulEquiv e).toMonoidHom
  rw [Subgroup.mem_map]
  refine ⟨fun ⟨hg2, hact⟩ ↦ ⟨g, ⟨?_, fun x ↦ by simpa using hact (e x)⟩, rfl⟩, ?_⟩
  · rw [← lmltEquivOfMulEquiv_dis e, Subgroup.mem_map] at hg2
    rcases hg2 with ⟨u, hu, hu_eq⟩; rwa [← (lmltEquivOfMulEquiv e).injective hu_eq]
  · rintro ⟨u, ⟨hu_dis, hu_act⟩, hu_eq⟩
    obtain rfl : u = g := (lmltEquivOfMulEquiv e).injective hu_eq
    exact ⟨by rw [← lmltEquivOfMulEquiv_dis e]; exact ⟨u, hu_dis, rfl⟩,
      fun y ↦ by simpa using hu_act (e.symm y)⟩

private lemma disRelCon_conEquivOfMulEquiv {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (α : Con Q₁) :
    disRelCon (conEquivOfMulEquiv e α) = admissibleEquivOfMulEquiv e (disRelCon α) :=
  Admissible.toSubgroup_injective (lmltEquivOfMulEquiv_disRel e α).symm

private lemma cayleySetoid_admissibleEquivOfMulEquiv {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (N : Admissible Q₁) (y₁ y₂ : Q₂) :
    cayleySetoid (admissibleEquivOfMulEquiv e N).toSubgroup y₁ y₂ ↔
      cayleySetoid N.toSubgroup (e.symm y₁) (e.symm y₂) := by
  simp only [cayleySetoid_rel]
  change leftMulGen y₁ * (leftMulGen y₂)⁻¹ ∈
      N.toSubgroup.map (lmltEquivOfMulEquiv e).toMonoidHom ↔ _
  have hgen : lmltEquivOfMulEquiv e (leftMulGen (e.symm y₁) * (leftMulGen (e.symm y₂))⁻¹) =
      leftMulGen y₁ * (leftMulGen y₂)⁻¹ := by simp [map_mul, map_inv]
  rw [← hgen, Subgroup.mem_map]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ by rwa [← (lmltEquivOfMulEquiv e).injective heq], fun h ↦ ⟨_, h, rfl⟩⟩

end MulEquivTransport

/-! ### Part 1 of Section 2: First Galois Connection and CDOs (`Thm \ref{galois_connection}`) -/

section FirstGaloisConnection

/-- `Theorem \ref{galois_connection}` (`[LTT, Theorem 1.10]`): the pair
$(\mathcal{O}_*, \mathrm{Dis}^*)$ forms a monotone Galois connection between $\mathcal{N}'(Q)$
and $\mathrm{Con}(Q)$ (`Galois_3.tex:512-514`). -/
theorem galoisConnection_orbit_disUpper (Q : Type*) [LeftQuasigroup Q] :
    GaloisConnection (orbitCongruence : Admissible Q → Con Q) disUpperCon := by
  intro N α
  refine ⟨fun h g hg ↦ ⟨N.le_dis hg, fun x ↦ h ⟨g, hg, rfl⟩⟩, fun h x y ⟨g, hg, heq⟩ ↦ ?_⟩
  subst heq; exact (h hg).2 y

theorem orbitCongruence_disUpperCon_orbitCongruence {Q : Type*} [LeftQuasigroup Q]
    (N : Admissible Q) :
    orbitCongruence (disUpperCon (orbitCongruence N)) = orbitCongruence N :=
  le_antisymm ((galoisConnection_orbit_disUpper Q).l_u_le _)
    (orbitCongruence_mono ((galoisConnection_orbit_disUpper Q).le_u_l _))

theorem disUpperCon_orbitCongruence_disUpperCon' {Q : Type*} [LeftQuasigroup Q]
    (α : Con Q) :
    disUpperCon (orbitCongruence (disUpperCon α)) = disUpperCon α :=
  disUpperCon_orbitCongruence_disUpperCon α

/-- Commuting diagram `(2)` (`\label{comuting diagram}`, `Galois_3.tex:519-524`). -/
theorem diagram_disUpper_quot {Q : Type*} [LeftQuasigroup Q] {α β : Con Q} (h : α ≤ β) :
    admissibleCorrespondence α ⟨disUpperCon β, disUpperCon_mono h⟩ = disUpperCon (quotCon h) :=
  Admissible.toSubgroup_injective (prop_pi_disUpper h).symm

/-- Commuting diagram `(3)` (`\label{comuting diagram_2}`, `Galois_3.tex:528-533`). -/
theorem diagram_orbit_quot {Q : Type*} [LeftQuasigroup Q] (α : Con Q) {N : Admissible Q}
    (h : disUpperCon (orbitCongruence (disUpperCon α)) ≤ N) :
    quotCon (orbitCongruence_disUpper_le α ((disUpperCon_orbitCongruence_disUpperCon α) ▸ h)) =
      orbitCongruence (admissibleCorrespondence (orbitCongruence (disUpperCon α)) ⟨N, h⟩) :=
  orbitCongruence_quot_eq α ((disUpperCon_orbitCongruence_disUpperCon α) ▸ h)

/-- A left quasigroup `Q` has *congruences determined by orbits* (`HasCDOs Q`) if the Galois
connection `(orbitCongruence, disUpperCon)` gives mutually inverse isomorphisms between
`Admissible Q` and `Con Q` (`Galois_3.tex:538`). -/
@[expose] def HasCDOs (Q : Type*) [LeftQuasigroup Q] : Prop :=
  (∀ α : Con Q, orbitCongruence (disUpperCon α) = α) ∧
    (∀ N : Admissible Q, disUpperCon (orbitCongruence N) = N)

theorem hasCDOs_def (Q : Type*) [LeftQuasigroup Q] :
    HasCDOs Q =
      ((∀ α : Con Q, orbitCongruence (disUpperCon α) = α) ∧
        (∀ N : Admissible Q, disUpperCon (orbitCongruence N) = N)) := rfl

@[simp] theorem hasCDOs_iff {Q : Type*} [LeftQuasigroup Q] :
    HasCDOs Q ↔
      (∀ α : Con Q, orbitCongruence (disUpperCon α) = α) ∧
        (∀ N : Admissible Q, disUpperCon (orbitCongruence N) = N) := Iff.rfl

section CDOsAPI
variable {Q : Type*} [LeftQuasigroup Q]

theorem hasCDOs_iff_bijective_disUpperCon :
    HasCDOs Q ↔ Function.Bijective (disUpperCon (Q := Q)) := by
  refine ⟨fun h ↦ ⟨Function.LeftInverse.injective h.1, Function.RightInverse.surjective h.2⟩,
    fun hbij ↦ ⟨fun α ↦ hbij.1 (disUpperCon_orbitCongruence_disUpperCon' α), fun N ↦ ?_⟩⟩
  obtain ⟨α, rfl⟩ := hbij.2 N; exact disUpperCon_orbitCongruence_disUpperCon' α

theorem hasCDOs_iff_bijective_orbitCongruence :
    HasCDOs Q ↔ Function.Bijective (orbitCongruence (Q := Q)) := by
  refine ⟨fun h ↦ ⟨Function.LeftInverse.injective h.2, Function.RightInverse.surjective h.1⟩,
    fun hbij ↦ ⟨fun α ↦ ?_, fun N ↦ hbij.1 (orbitCongruence_disUpperCon_orbitCongruence N)⟩⟩
  obtain ⟨N, rfl⟩ := hbij.2 α; exact orbitCongruence_disUpperCon_orbitCongruence N

/-- Order isomorphism `Admissible Q ≃o Con Q` witnessed by `(orbitCongruence, disUpperCon)` when
`HasCDOs Q` holds. -/
@[expose] def HasCDOs.orderIso (h : HasCDOs Q) : Admissible Q ≃o Con Q where
  toFun := orbitCongruence
  invFun := disUpperCon
  left_inv := h.2
  right_inv := h.1
  map_rel_iff' {N M} :=
    ⟨fun hle ↦ by rw [← h.2 N, ← h.2 M]; exact disUpperCon_mono hle, orbitCongruence_mono⟩

@[simp] theorem HasCDOs.orderIso_apply (h : HasCDOs Q) (N : Admissible Q) :
    h.orderIso N = orbitCongruence N := rfl
@[simp] theorem HasCDOs.orderIso_symm_apply (h : HasCDOs Q) (α : Con Q) :
    h.orderIso.symm α = disUpperCon α := rfl

/-- If `Q` has CDOs, then `Q` is connected by `dis Q` (`Galois_3.tex:538`). -/
theorem HasCDOs.isConnectedBy_dis (h : HasCDOs Q) : IsConnectedBy Q (dis Q) := by
  have htop : orbitCongruence (⊤ : Admissible Q) = ⊤ := by rw [← disUpperCon_top]; exact h.1 ⊤
  exact congrArg Congruence.toSetoid htop

/-- Quotient descent of injectivity of `disUpperCon` via diagram `(2)` (`Galois_3.tex:541`). -/
theorem disUpperCon_quot_injective_of_injective
    (hinj : Function.Injective (disUpperCon (Q := Q))) (α : Con Q) :
    Function.Injective (disUpperCon (Q := Quot α)) := fun η₁ η₂ heq ↦ by
  let β₁ := (conCorrespondence α).symm η₁; let β₂ := (conCorrespondence α).symm η₂
  have e₁ : quotCon β₁.2 = η₁ := (conCorrespondence α).apply_symm_apply η₁
  have e₂ : quotCon β₂.2 = η₂ := (conCorrespondence α).apply_symm_apply η₂
  rw [← e₁, ← e₂, ← diagram_disUpper_quot β₁.2, ← diagram_disUpper_quot β₂.2] at heq
  rw [← e₁, ← e₂,
    Subtype.ext (hinj (congrArg Subtype.val ((admissibleCorrespondence α).injective heq)))]

/-- CDOs are preserved under quotients (`Galois_3.tex:549-551`). -/
theorem HasCDOs.quot (h : HasCDOs Q) (α : Con Q) : HasCDOs (Quot α) := by
  rw [hasCDOs_iff_bijective_disUpperCon]
  have hbij := hasCDOs_iff_bijective_disUpperCon.mp h
  refine ⟨disUpperCon_quot_injective_of_injective hbij.1 α, fun K ↦ ?_⟩
  let N := (admissibleCorrespondence α).symm K; let β := orbitCongruence N.1
  have hαβ : α ≤ β := le_trans (le_of_eq (h.1 α).symm) (orbitCongruence_mono N.2)
  refine ⟨quotCon hαβ, ?_⟩
  rw [← diagram_disUpper_quot hαβ,
    show (⟨disUpperCon β, disUpperCon_mono hαβ⟩ : {M : Admissible Q // disUpperCon α ≤ M}) = N
      from Subtype.ext (h.2 N.1)]
  exact (admissibleCorrespondence α).apply_symm_apply K

end CDOsAPI

/-- CDOs are invariant under left quasigroup isomorphisms. -/
theorem HasCDOs.of_mulEquiv {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (h : HasCDOs Q₁) :
    HasCDOs Q₂ := by
  rw [hasCDOs_iff] at h ⊢
  refine ⟨fun β ↦ ?_, fun M ↦ ?_⟩
  · obtain ⟨α, rfl⟩ := (conEquivOfMulEquiv e).surjective β
    rw [disUpperCon_conEquivOfMulEquiv, orbitCongruence_admissibleEquivOfMulEquiv, h.1 α]
  · obtain ⟨N, rfl⟩ := (admissibleEquivOfMulEquiv e).surjective M
    rw [orbitCongruence_admissibleEquivOfMulEquiv, disUpperCon_conEquivOfMulEquiv, h.2 N]

/-- `Corollary \ref{factor of FG 1}`: the class of left quasigroups having CDOs is closed under
homomorphic images (`Galois_3.tex:549-551`). -/
theorem HasCDOs.of_surjective {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (f : Q₁ →ₙ* Q₂) (hf : Function.Surjective f)
    (h : HasCDOs Q₁) : HasCDOs Q₂ :=
  HasCDOs.of_mulEquiv (quotKerEquivOfSurjective f hf) (h.quot (Con.ker f))

end FirstGaloisConnection

/-! ### Part 2 of Section 2: Simple Left Quasigroups Example (`Galois_3.tex:557-565`) -/

section SimpleLeftQuasigroups

/-- For any left quasigroup `Q`, `dis Q = ⊥` iff `cayleyKernel Q = ⊤` (`Galois_3.tex:558`). -/
theorem dis_eq_bot_iff_cayleyKernel_eq_top (Q : Type*) [LeftQuasigroup Q] :
    dis Q = ⊥ ↔ cayleyKernel Q = ⊤ := by
  refine ⟨fun h ↦ Setoid.ext fun x y ↦ ?_, fun h ↦ ?_⟩
  · change leftMulGen x * (leftMulGen y)⁻¹ ∈ (⊥ : Subgroup (lmlt Q)) ↔ True
    rw [← h]; exact iff_true_intro (leftMulGen_mul_inv_mem_disRel trivial)
  · exact (le_cayleyKernel_iff_disRel_eq_bot (⊤ : Con Q)).mp fun _ _ _ ↦ by rw [h]; trivial

@[simp] theorem disUpperCon_bot (Q : Type*) [LeftQuasigroup Q] :
    disUpperCon (⊥ : Con Q) = ⊥ := by
  apply Admissible.ext; intro g
  change (g ∈ dis Q ∧ ∀ x : Q, (⊥ : Con Q) (g.1 x) x) ↔ g ∈ (⊥ : Subgroup (lmlt Q))
  rw [Subgroup.mem_bot]
  exact ⟨fun ⟨_, hx⟩ ↦ Subtype.ext (Equiv.ext hx),
    fun heq ↦ ⟨heq ▸ (dis Q).one_mem, fun x ↦ by rw [heq]; rfl⟩⟩

section Simple
variable {Q : Type u} [LeftQuasigroup Q]

theorem IsSimple.admissible_eq_bot_or_top (hs : IsSimple Q) (N : Admissible Q) :
    N = ⊥ ∨ N = ⊤ := by
  rcases hs.2 (orbitCongruence N) with hbot | htop
  · left; apply Admissible.ext; intro g
    change g ∈ N.toSubgroup ↔ g ∈ (⊥ : Subgroup (lmlt Q)); rw [Subgroup.mem_bot]
    refine ⟨fun hg ↦ Subtype.ext (Equiv.Perm.ext fun x ↦ ?_),
      fun heq ↦ heq ▸ N.toSubgroup.one_mem⟩
    have horb : orbitCongruence N (g.1 x) x := ⟨g, hg, rfl⟩
    rwa [hbot, Congruence.bot_rel] at horb
  · right; refine eq_top_iff.mpr ?_
    have hdis := (isAdmissible_iff_disRel_orbit_le.mp N.isAdmissible).2.1
    rw [show orbitSetoid N.toSubgroup = (⊤ : Con Q).toSetoid from
      congrArg Congruence.toSetoid htop] at hdis
    rw [← disRelCon_top]; exact hdis

theorem IsSimple.dis_eq_bot_iff_cayleyKernel_eq_top (_ : IsSimple Q) :
    dis Q = ⊥ ↔ cayleyKernel Q = ⊤ :=
  Papers.arxiv_2311_14574.dis_eq_bot_iff_cayleyKernel_eq_top Q

theorem IsSimple.hasCDOs_of_cayleyKernel_ne_top (hs : IsSimple Q)
    (hcay : cayleyKernel Q ≠ ⊤) : HasCDOs Q := by
  have hdis_ne : dis Q ≠ ⊥ := by rwa [ne_eq, hs.dis_eq_bot_iff_cayleyKernel_eq_top]
  have horb_top : orbitCongruence (⊤ : Admissible Q) = ⊤ := by
    rcases hs.2 (orbitCongruence (⊤ : Admissible Q)) with hbot | htop
    · have hle := admissible_le_disUpperCon_orbitCongruence (⊤ : Admissible Q)
      rw [hbot, disUpperCon_bot] at hle
      exact (hdis_ne (le_bot_iff.mp (show dis Q ≤ ⊥ from hle))).elim
    · exact htop
  refine ⟨fun α ↦ ?_, fun N ↦ ?_⟩
  · rcases hs.2 α with rfl | rfl
    · rw [disUpperCon_bot, orbitCongruence_bot]
    · rw [disUpperCon_top, horb_top]
  · rcases hs.admissible_eq_bot_or_top N with rfl | rfl
    · rw [orbitCongruence_bot, disUpperCon_bot]
    · rw [horb_top, disUpperCon_top]

private def conOfPermPres {X : Type u} [LeftQuasigroup X] (σ : Equiv.Perm X)
    (hσ : ∀ x y : X, x * y = σ y) (s : Setoid X)
    (hs : ∀ x y : X, s x y ↔ s (σ x) (σ y)) : Con X :=
  Con.mk' s (fun {_ _ y₁ y₂} _ hy ↦ by rw [hσ, hσ]; exact (hs y₁ y₂).mp hy)
    (fun {_ _ y₁ y₂} _ hy ↦ by
      have hldiv : ∀ a b : X, LeftQuasigroup.ldiv a b = σ.symm b := fun a b ↦ σ.injective (by
        rw [← hσ a (LeftQuasigroup.ldiv a b), LeftQuasigroup.mul_ldiv_cancel,
          Equiv.apply_symm_apply])
      rw [hldiv, hldiv]; exact (hs (σ.symm y₁) (σ.symm y₂)).mpr (by simpa using hy))

private def conOfZPowStep {X : Type u} [LeftQuasigroup X] (σ : Equiv.Perm X)
    (hσ : ∀ x y : X, x * y = σ y) (m : ℤ) : Con X :=
  let s : Setoid X :=
    { r := fun x y ↦ ∃ k : ℤ, (σ ^ (m * k)) x = y
      iseqv :=
        { refl := fun x ↦ ⟨0, by simp⟩
          symm := fun {x y} ⟨k, hk⟩ ↦ ⟨-k, by
            rw [← hk, mul_neg]; change (σ ^ (-(m * k)) * σ ^ (m * k)) x = x
            rw [← zpow_add, neg_add_cancel, zpow_zero]; rfl⟩
          trans := fun {x y z} ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₂ + k₁, by
            rw [← hk₂, ← hk₁, mul_add, zpow_add, Equiv.Perm.mul_apply]⟩ } }
  conOfPermPres σ hσ s fun x y ↦ by
    have hcomm : ∀ k : ℤ, (σ ^ (m * k)) * σ = σ * (σ ^ (m * k)) := fun k ↦
      (Commute.refl σ).zpow_left _
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa [hk] using DFunLike.congr_fun (hcomm k) x⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
    have h := congrArg σ.symm (DFunLike.congr_fun (hcomm k) x)
    simp only [Equiv.Perm.mul_apply, Equiv.symm_apply_apply] at h
    rw [hk, Equiv.symm_apply_apply] at h; exact h.symm

/-- Classification of simple idempotent left quasigroups with `cayleyKernel Q = ⊤`:
$Q \cong \mathcal{P}_2$ (`Galois_3.tex:560`). -/
theorem IsSimple.mulEquiv_projTwo_of_cayleyKernel_eq_top (hs : IsSimple Q)
    (hcay : cayleyKernel Q = ⊤) (hid : Quasigroup.IsIdempotent Q) :
    Nonempty (Q ≃* ProjTwo) := by
  classical
  have hmul : ∀ x y : Q, x * y = y := fun x y ↦ by
    rw [cayleyKernel_rel_iff_forall.mp (by rw [hcay]; trivial : cayleyKernel Q x y) y, hid y]
  obtain ⟨a, b, hab⟩ := hs.1.exists_pair_ne
  have htwo : ∀ x : Q, x = a ∨ x = b := fun c ↦ by
    by_contra hcab; push Not at hcab
    let s : Setoid Q :=
      { r := fun x y ↦ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
        iseqv :=
          { refl := fun x ↦ Or.inl rfl
            symm := by rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto
            trans := by rintro x y z (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                          (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all } }
    rcases hs.2 (conOfPermPres 1 hmul s fun _ _ ↦ Iff.rfl) with hbot | htop
    · have hrel : (conOfPermPres 1 hmul s fun _ _ ↦ Iff.rfl) a b := Or.inr (Or.inl ⟨rfl, rfl⟩)
      rw [hbot, Congruence.bot_rel] at hrel; exact hab hrel
    · have hrel : (conOfPermPres 1 hmul s fun _ _ ↦ Iff.rfl) a c := by rw [htop]; trivial
      rcases hrel with h1 | ⟨_, h2⟩ | ⟨h1, _⟩ <;>
        [exact hcab.1 h1.symm; exact hcab.2 h2; exact hab h1]
  exact ⟨{
    toFun := fun x ↦ if x = a then ⟨0⟩ else ⟨1⟩
    invFun := fun p ↦ if p.val = 0 then a else b
    left_inv := fun x ↦ by rcases htwo x with rfl | rfl <;> simp [hab.symm]
    right_inv := fun ⟨p⟩ ↦ by fin_cases p <;> simp [hab.symm]
    map_mul' := fun x y ↦ by rw [hmul x y, ProjTwo.mul_def]
  }⟩

/-- Classification of simple non-idempotent left quasigroups with `cayleyKernel Q = ⊤`:
$Q \cong \mathrm{Aff}(\mathbb{Z}_p, 0, 1, 1)$ for a prime $p$ (`Galois_3.tex:560`). -/
theorem IsSimple.exists_prime_mulEquiv_affineLQ_of_cayleyKernel_eq_top (hs : IsSimple Q)
    (hcay : cayleyKernel Q = ⊤) (hnid : ¬ Quasigroup.IsIdempotent Q) :
    ∃ p : ℕ, Nat.Prime p ∧
      Nonempty (Q ≃* AffineLQ (ZMod p) 0 (AddEquiv.refl (ZMod p)) 1) := by
  classical
  obtain ⟨x₀, _, _⟩ := hs.1.exists_pair_ne
  let σ : Equiv.Perm Q := LeftQuasigroup.leftMulPerm x₀
  have hmul : ∀ x y : Q, x * y = σ y := fun x y ↦
    cayleyKernel_rel_iff_forall.mp (by rw [hcay]; trivial : cayleyKernel Q x x₀) y
  have hno_fix : ∀ x : Q, σ x ≠ x := fun e he ↦ by
    let s : Setoid Q :=
      { r := fun x y ↦ (x = e ∧ y = e) ∨ (x ≠ e ∧ y ≠ e)
        iseqv :=
          { refl := fun x ↦ by by_cases hx : x = e <;> simp [hx]
            symm := by rintro x y (⟨rfl, rfl⟩ | ⟨h1, h2⟩) <;> tauto
            trans := by rintro x y z (⟨rfl, rfl⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩) <;> tauto } }
    let α := conOfPermPres σ hmul s fun x y ↦ by
      have hiff : ∀ z : Q, σ z = e ↔ z = e := fun z ↦
        ⟨fun hz ↦ σ.injective (hz.trans he.symm), fun hz ↦ hz ▸ he⟩
      change ((x = e ∧ y = e) ∨ (x ≠ e ∧ y ≠ e)) ↔
        ((σ x = e ∧ σ y = e) ∨ (σ x ≠ e ∧ σ y ≠ e))
      simp [hiff]
    rcases hs.2 α with hbot | htop
    · have hpair : ∀ y : Q, y ≠ e → ∀ z : Q, z ≠ e → y = z := fun y hy z hz ↦ by
        have hrel : α y z := Or.inr ⟨hy, hz⟩; rwa [hbot, Congruence.bot_rel] at hrel
      exact hnid fun x ↦ (hmul x x).trans (by
        by_cases hx : x = e
        · exact hx ▸ he
        · exact hpair _ (fun hxe ↦ hx (σ.injective (hxe.trans he.symm))) _ hx)
    · obtain ⟨a, b, hab⟩ := hs.1.exists_pair_ne
      have ha : α e a := by rw [htop]; trivial
      have hb : α e b := by rw [htop]; trivial
      rcases ha with ⟨_, rfl⟩ | ⟨hne, _⟩
      · rcases hb with ⟨_, rfl⟩ | ⟨hne, _⟩ <;> [exact hab rfl; exact hne rfl]
      · exact hne rfl
  have htrans : ∀ x y : Q, ∃ k : ℤ, (σ ^ k) x = y := by
    rcases hs.2 (conOfZPowStep σ hmul 1) with hbot | htop
    · exfalso; have hrel : (conOfZPowStep σ hmul 1) x₀ (σ x₀) := ⟨1, by simp⟩
      rw [hbot, Congruence.bot_rel] at hrel; exact hno_fix x₀ hrel.symm
    · intro x y; obtain ⟨k, hk⟩ : (conOfZPowStep σ hmul 1) x y := by rw [htop]; trivial
      exact ⟨k, by simpa using hk⟩
  have hzpow_step : ∀ d : ℤ, (σ ^ d) x₀ = x₀ ∨ ∃ k : ℤ, (σ ^ (d * k - 1)) x₀ = x₀ := fun d ↦ by
    rcases hs.2 (conOfZPowStep σ hmul d) with hbot | htop
    · left; have hrel : conOfZPowStep σ hmul d x₀ ((σ ^ d) x₀) := ⟨1, by simp⟩
      rwa [hbot, Congruence.bot_rel, eq_comm] at hrel
    · right; obtain ⟨k, hk⟩ : conOfZPowStep σ hmul d x₀ (σ x₀) := by rw [htop]; trivial
      refine ⟨k, ?_⟩
      rw [sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply]
      have hc := DFunLike.congr_fun ((Commute.refl σ).zpow_left (d * k) |>.inv_right) x₀
      change (σ ^ (d * k)) (σ⁻¹ x₀) = σ⁻¹ ((σ ^ (d * k)) x₀) at hc
      change (σ ^ (d * k)) (σ⁻¹ x₀) = x₀; rw [hc, hk]; simp
  have hex_pos : ∃ n : ℕ, 0 < n ∧ (σ ^ n) x₀ = x₀ := by
    by_contra hinf; push Not at hinf
    have hinj_z : ∀ k : ℤ, (σ ^ k) x₀ = x₀ → k = 0 := fun k hk ↦ by
      rcases lt_trichotomy k 0 with hlt | rfl | hgt
      · lift -k to ℕ using (by omega) with n hn
        have hinv : (σ ^ n) x₀ = x₀ := by
          have := (σ ^ k).symm_apply_eq.mpr hk.symm
          change ((σ ^ k)⁻¹) x₀ = x₀ at this; rwa [← zpow_neg, ← hn, zpow_natCast] at this
        exact (hinf n (by omega) hinv).elim
      · rfl
      · lift k to ℕ using (by omega) with n hn
        exact (hinf n (by omega) (by simpa [← hn] using hk)).elim
    rcases hzpow_step 2 with h2 | ⟨k, hk⟩ <;> [have := hinj_z 2 h2; have := hinj_z _ hk] <;> omega
  let p : ℕ := Nat.find hex_pos
  have hp_spec : 0 < p ∧ (σ ^ p) x₀ = x₀ := Nat.find_spec hex_pos
  have hp_pos : 0 < p := hp_spec.1
  have hp_pow : (σ ^ p) x₀ = x₀ := hp_spec.2
  have hp_ge2 : 2 ≤ p := by
    by_contra hlt; have hp1 : p = 1 := by omega
    rw [hp1, pow_one] at hp_pow; exact hno_fix x₀ hp_pow
  have hpow_zpow_mul : ∀ q : ℤ, (σ ^ ((p : ℤ) * q)) x₀ = x₀ := fun q ↦ by
    have hp1 : (σ ^ (p : ℤ)) x₀ = x₀ := by simpa using hp_pow
    have h1 : (σ ^ (-(p : ℤ))) x₀ = x₀ := by
      rw [zpow_neg]; exact (σ ^ (p : ℤ)).symm_apply_eq.mpr hp1.symm
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih => rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, hp1, ih]
    | pred n ih => rw [mul_sub, mul_one, sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, h1, ih]
  have hpow_z_dvd : ∀ k : ℤ, (σ ^ k) x₀ = x₀ ↔ (p : ℤ) ∣ k := fun k ↦ by
    refine ⟨fun hk ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ hpow_zpow_mul q⟩
    have hr0 : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (by omega)
    have hrp : k % (p : ℤ) < p := Int.emod_lt_of_pos k (by omega)
    have hdiv : k = (p : ℤ) * (k / (p : ℤ)) + k % (p : ℤ) := (Int.mul_ediv_add_emod k p).symm
    have hr_pow : (σ ^ (k % (p : ℤ))) x₀ = x₀ := by
      rw [hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply, hpow_zpow_mul (k / (p : ℤ))] at hk
      exact hk
    by_cases hr_eq : k % (p : ℤ) = 0
    · exact Int.dvd_of_emod_eq_zero hr_eq
    · obtain ⟨rn, hrn⟩ := Int.eq_ofNat_of_zero_le hr0
      rw [hrn] at hr_pow
      exact (Nat.find_min hex_pos (by omega : rn < p) ⟨by omega, by simpa using hr_pow⟩).elim
  have hp_prime : Nat.Prime p := by
    rw [Nat.prime_def_lt']
    refine ⟨hp_ge2, fun d hd2 hdp hd_dvd ↦ ?_⟩
    rcases hzpow_step d with hbot | ⟨k, hk⟩
    · exact Nat.find_min hex_pos hdp ⟨by omega, by simpa using hbot⟩
    · have hdvd_1 : (d : ℤ) ∣ 1 := by
        simpa using dvd_sub (dvd_mul_right (d : ℤ) k)
          (dvd_trans (Int.ofNat_dvd.mpr hd_dvd) ((hpow_z_dvd _).mp hk))
      have : (d : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd_1; omega
  have : NeZero p := ⟨hp_pos.ne'⟩; have : Fact (1 < p) := ⟨by omega⟩
  have hpow_z_mod : ∀ a b : ℤ, (a : ℤ) ≡ b [ZMOD p] → (σ ^ a) x₀ = (σ ^ b) x₀ := fun a b hab ↦ by
    have hcomp := congrArg (σ ^ b) ((hpow_z_dvd (a - b)).mpr (Int.modEq_iff_dvd.mp hab.symm))
    change (σ ^ b * σ ^ (a - b)) x₀ = (σ ^ b) x₀ at hcomp; rwa [← zpow_add, add_sub_cancel] at hcomp
  let f : AffineLQ (ZMod p) 0 (AddEquiv.refl (ZMod p)) 1 →ₙ* Q :=
    { toFun := fun a ↦ (σ ^ (a.val.val : ℤ)) x₀
      map_mul' := fun a b ↦ by
        rw [hmul, AffineLQ.val_mul]
        have hzero : (0 : AddMonoid.End (ZMod p)) a.val = 0 := rfl
        rw [hzero, AddEquiv.refl_apply, zero_add]
        have hmod : ((b.val + 1 : ZMod p).val : ℤ) ≡ (b.val.val : ℤ) + 1 [ZMOD p] := by
          rw [ZMod.val_add, ZMod.val_one p]; simp [Int.ModEq]
        rw [hpow_z_mod _ _ hmod, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        exact DFunLike.congr_fun ((Commute.refl σ).zpow_left (b.val.val : ℤ)) x₀ }
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · have hsub : (σ ^ ((a.val.val : ℤ) - (b.val.val : ℤ))) x₀ = x₀ := by
        have := congrArg (σ ^ (-(b.val.val : ℤ))) hab
        change (σ ^ (-(b.val.val : ℤ)) * σ ^ (a.val.val : ℤ)) x₀ =
          (σ ^ (-(b.val.val : ℤ)) * σ ^ (b.val.val : ℤ)) x₀ at this
        rwa [← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, neg_add_eq_sub] at this
      have ha_lt : a.val.val < p := ZMod.val_lt a.val
      have hb_lt : b.val.val < p := ZMod.val_lt b.val
      obtain ⟨q, hq⟩ := (hpow_z_dvd _).mp hsub
      have hq0 : q = 0 := by
        rcases lt_trichotomy q 0 with hlt | rfl | hgt
        · have := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (show (0 : ℤ) ≤ p by omega)
          omega
        · rfl
        · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (show (0 : ℤ) ≤ p by omega)
          omega
      rw [hq0, mul_zero] at hq; ext; exact ZMod.val_injective p (by omega)
    · obtain ⟨k, hk⟩ := htrans x₀ y
      refine ⟨⟨(k : ZMod p)⟩, ?_⟩
      change (σ ^ ((k : ZMod p).val : ℤ)) x₀ = y
      have hmod : ((k : ZMod p).val : ℤ) ≡ k [ZMOD p] := by
        rw [Int.modEq_iff_dvd]
        have := ZMod.intCast_zmod_eq_zero_iff_dvd (k - ((k : ZMod p).val : ℤ)) p
        rw [← this]; simp
      rw [hpow_z_mod _ _ hmod, hk]
  exact ⟨p, hp_prime, ⟨(MulEquiv.ofBijective f hbij).symm⟩⟩

/-- Simple idempotent left quasigroups of size bigger than `2` have CDOs (`Galois_3.tex:564`). -/
theorem IsSimple.hasCDOs_of_isIdempotent_of_exists_three_ne (hs : IsSimple Q)
    (hid : Quasigroup.IsIdempotent Q)
    (hthree : ∃ x y z : Q, x ≠ y ∧ x ≠ z ∧ y ≠ z) : HasCDOs Q := by
  apply hs.hasCDOs_of_cayleyKernel_ne_top; intro hcay
  obtain ⟨e⟩ := hs.mulEquiv_projTwo_of_cayleyKernel_eq_top hcay hid
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := hthree
  have h2 : ∀ u : ProjTwo, u.val.val = 0 ∨ u.val.val = 1 := fun u ↦ by have := u.val.isLt; omega
  have hinj : ∀ a b : Q, (e a).val.val = (e b).val.val → a = b := fun a b h ↦
    e.injective (ProjTwo.ext (Fin.ext h))
  rcases h2 (e x) with hx | hx <;> rcases h2 (e y) with hy | hy <;>
    rcases h2 (e z) with hz | hz <;>
    first | exact hxy (hinj x y (hx.trans hy.symm)) | exact hxz (hinj x z (hx.trans hz.symm)) |
      exact hyz (hinj y z (hy.trans hz.symm))

end Simple
end SimpleLeftQuasigroups

/-! ### Part 3 of Section 2: Second Galois Connection and CDSg (`Galois_3.tex:589-678`) -/

section SecondGaloisConnection

/-- Lattice of normal subgroups of `lmlt Q`. -/
abbrev NormalSubgroupLmlt (Q : Type*) [LeftQuasigroup Q] :=
  {N : Subgroup (lmlt Q) // N.Normal}

/-- `Proposition \ref{galois_connection_2}`: the pair $(\mathrm{Dis}_*, \mathrm{con}_*)$ forms
a monotone Galois connection between $\mathrm{Equiv}(Q)$ and the lattice of normal subgroups of
$\mathrm{LMlt}(Q)$ (`Galois_3.tex:589-595`). -/
theorem galoisConnection_disRel_cayleySetoid (Q : Type*) [LeftQuasigroup Q] :
    GaloisConnection
      (fun r : Setoid Q ↦ (⟨disRel r.r, disRel_normal r.r⟩ : NormalSubgroupLmlt Q))
      (fun N : NormalSubgroupLmlt Q ↦ cayleySetoid N.1) := by
  intro r N
  refine ⟨fun h x y hxy ↦ h (leftMulGen_mul_inv_mem_disRel hxy), fun h ↦ ?_⟩
  change disRel r.r ≤ N.1; rw [disRel_def, Subgroup.closure_le]
  rintro _ ⟨k, x, y, hxy, rfl⟩; exact N.2.conj_mem _ (h hxy) k

/-- Forward map $\pi_\alpha : \mathcal{N}'(Q) \to \mathcal{N}'(Q/\alpha)$ on all admissible
subgroups (`Galois_3.tex:606`). -/
@[expose] def admissibleMap {Q : Type*} [LeftQuasigroup Q] (α : Con Q) (N : Admissible Q) :
    Admissible (Quot α) where
  toSubgroup := N.toSubgroup.map (lmltMap α)
  normal' := normal_map_lmltMap α N.normal
  le_dis' := admissibleForward_le_dis α N
  orbit_le_cayley' := admissibleForward_orbit_le_cayley α N

@[simp] theorem admissibleMap_toSubgroup {Q : Type*} [LeftQuasigroup Q] (α : Con Q)
    (N : Admissible Q) : (admissibleMap α N).toSubgroup = N.toSubgroup.map (lmltMap α) := rfl

/-- Commuting diagram `(4)` (`\label{comuting diagram_1}`, `Galois_3.tex:604-609`). -/
theorem diagram_disRel_quot {Q : Type*} [LeftQuasigroup Q] {α β : Con Q} (h : α ≤ β) :
    disRelCon (quotCon h) = admissibleMap α (disRelCon β) :=
  Admissible.toSubgroup_injective (prop_pi_disRel h)

/-- Commuting diagram `(5)` (`\label{comuting diagram_3}`, `Galois_3.tex:613-618`). -/
theorem diagram_cayleySetoid_quot {Q : Type*} [LeftQuasigroup Q] (α : Con Q) {N : Admissible Q}
    (h : disUpperCon α ≤ N) :
    quotSetoid (le_trans (le_cayleySetoid_disUpper α) (cayleySetoid_mono h)) =
      cayleySetoid (admissibleCorrespondence α ⟨N, h⟩).toSubgroup :=
  cayleySetoid_quot_eq α h

/-- A left quasigroup `Q` has *congruences determined by subgroups* (`HasCDSg Q`) if the pair
`(disRelCon, cayleySetoid)` provides an order isomorphism between `Con Q` and `Admissible Q`
(`Galois_3.tex:624`). -/
@[expose] def HasCDSg (Q : Type*) [LeftQuasigroup Q] : Prop :=
  ∃ e : Con Q ≃o Admissible Q,
    (∀ α : Con Q, e α = disRelCon α) ∧
      (∀ N : Admissible Q, (e.symm N).toSetoid = cayleySetoid N.toSubgroup)

theorem hasCDSg_def (Q : Type*) [LeftQuasigroup Q] :
    HasCDSg Q =
      (∃ e : Con Q ≃o Admissible Q,
        (∀ α : Con Q, e α = disRelCon α) ∧
          (∀ N : Admissible Q, (e.symm N).toSetoid = cayleySetoid N.toSubgroup)) := rfl

@[simp] theorem hasCDSg_iff {Q : Type*} [LeftQuasigroup Q] :
    HasCDSg Q ↔
      ∃ e : Con Q ≃o Admissible Q,
        (∀ α : Con Q, e α = disRelCon α) ∧
          (∀ N : Admissible Q, (e.symm N).toSetoid = cayleySetoid N.toSubgroup) := Iff.rfl

section CDSgAPI
variable {Q : Type*} [LeftQuasigroup Q]

theorem hasCDSg_iff_bijective_and_eq :
    HasCDSg Q ↔
      (∀ N : Admissible Q, ∃ α : Con Q, α.toSetoid = cayleySetoid N.toSubgroup) ∧
        (∀ α : Con Q, cayleySetoid (disRel α) = α.toSetoid) ∧
        (∀ N : Admissible Q, disRel (cayleySetoid N.toSubgroup) = N.toSubgroup) := by
  refine ⟨fun ⟨e, hf, hb⟩ ↦ ⟨fun N ↦ ⟨e.symm N, hb N⟩, fun α ↦ ?_, fun N ↦ ?_⟩,
    fun ⟨hcon, hcay, hdis⟩ ↦ ?_⟩
  · have hsub := hb (disRelCon α); conv_lhs at hsub => rw [← hf α, e.symm_apply_apply]
    exact hsub.symm
  · have heq := congrArg Admissible.toSubgroup ((hf (e.symm N)).symm.trans (e.apply_symm_apply N))
    change disRel (e.symm N) = N.toSubgroup at heq; rwa [← hb N]
  · classical
    let inv : Admissible Q → Con Q := fun N ↦ Classical.choose (hcon N)
    have hinv_spec : ∀ N : Admissible Q, (inv N).toSetoid = cayleySetoid N.toSubgroup :=
      fun N ↦ Classical.choose_spec (hcon N)
    exact ⟨{
      toFun := disRelCon, invFun := inv
      left_inv := fun α ↦ Congruence.ext fun x y ↦ by
        change (inv (disRelCon α)).toSetoid x y ↔ α.toSetoid x y
        rw [hinv_spec (disRelCon α), disRelCon_toSubgroup, hcay α]
      right_inv := fun N ↦ Admissible.toSubgroup_injective (by
        have hrel : ∀ x y : Q, (inv N) x y ↔ cayleySetoid N.toSubgroup x y := fun x y ↦
          Setoid.ext_iff.mp (hinv_spec N) x y
        have hdis_eq : disRel (inv N) = disRel (cayleySetoid N.toSubgroup) := by
          ext g; simp only [disRel_def, hrel]
        change disRel (inv N) = N.toSubgroup; rw [hdis_eq]; exact hdis N)
      map_rel_iff' := fun {α β} ↦
        ⟨fun h x y hxy ↦ by
          change α.toSetoid x y at hxy; change β.toSetoid x y
          rw [← hcay α] at hxy; rw [← hcay β]; exact cayleySetoid_mono h hxy, disRelCon_mono⟩
    }, fun _ ↦ rfl, hinv_spec⟩

/-- Every left quasigroup having CDSg is faithful (`Galois_3.tex:737`). -/
theorem HasCDSg.isFaithful (h : HasCDSg Q) : IsFaithful Q := by
  obtain ⟨e, hf, hb⟩ := h
  have h1 : (⊥ : Con Q).toSetoid = (e.symm (disRelCon ⊥)).toSetoid := by
    rw [← hf ⊥, e.symm_apply_apply]
  rw [hb (disRelCon ⊥), disRelCon_bot, Admissible.toSubgroup_bot] at h1; exact h1.symm

end CDSgAPI

/-- CDSg is invariant under left quasigroup isomorphisms. -/
theorem HasCDSg.of_mulEquiv {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (h : HasCDSg Q₁) :
    HasCDSg Q₂ := by
  obtain ⟨iso, hfwd, hbwd⟩ := h
  let iso' : Con Q₂ ≃o Admissible Q₂ :=
    ((conEquivOfMulEquiv e).symm.trans iso).trans (admissibleEquivOfMulEquiv e)
  refine ⟨iso', fun β ↦ ?_, fun M ↦ ?_⟩
  · obtain ⟨α, rfl⟩ := (conEquivOfMulEquiv e).surjective β
    simp only [iso', OrderIso.trans_apply, OrderIso.symm_apply_apply]
    rw [hfwd α, disRelCon_conEquivOfMulEquiv]
  · obtain ⟨N, rfl⟩ := (admissibleEquivOfMulEquiv e).surjective M
    simp only [iso', OrderIso.symm_trans_apply, OrderIso.symm_symm, OrderIso.symm_apply_apply]
    ext y₁ y₂; change (iso.symm N).toSetoid (e.symm y₁) (e.symm y₂) ↔ _
    rw [Setoid.ext_iff.mp (hbwd N) _ _, cayleySetoid_admissibleEquivOfMulEquiv]

/-- `Example \ref{example of CDSg}` (i): every simple Cayley left quasigroup with
`cayleyKernel Q ≠ ⊤` is faithful and has CDSg (`Galois_3.tex:678`). -/
theorem IsSimple.isFaithful_of_isCayley_of_cayleyKernel_ne_top {Q : Type*} [LeftQuasigroup Q]
    (hs : IsSimple Q) (hc : IsCayley Q) (hne : cayleyKernel Q ≠ ⊤) : IsFaithful Q := by
  obtain ⟨α, hα⟩ := hc
  rcases hs.2 α with hbot | htop
  · rw [isFaithful_def, ← hα, hbot]; rfl
  · exfalso; apply hne; rw [← hα, htop]; rfl

theorem IsSimple.hasCDSg_of_isCayley_of_cayleyKernel_ne_top {Q : Type*} [LeftQuasigroup Q]
    (hs : IsSimple Q) (hc : IsCayley Q) (hne : cayleyKernel Q ≠ ⊤) : HasCDSg Q := by
  have hf : IsFaithful Q := hs.isFaithful_of_isCayley_of_cayleyKernel_ne_top hc hne
  have hcon_top : cayleySetoid (dis Q) = ⊤ := by
    rw [dis_def]; exact eq_top_iff.mpr (le_cayleySetoid_disRel ⊤)
  rw [hasCDSg_iff_bijective_and_eq]
  refine ⟨fun N ↦ ?_, fun α ↦ ?_, fun N ↦ ?_⟩
  · rcases hs.admissible_eq_bot_or_top N with rfl | rfl
    · exact ⟨⊥, by rw [Admissible.toSubgroup_bot, ← cayleyKernel_def, hf]; rfl⟩
    · exact ⟨⊤, by rw [Admissible.toSubgroup_top, hcon_top]; rfl⟩
  · rcases hs.2 α with rfl | rfl
    · have : disRel (⊥ : Con Q) = ⊥ := disRelCon_bot |> congrArg Admissible.toSubgroup
      rw [this, ← cayleyKernel_def, hf]; rfl
    · exact hcon_top
  · rcases hs.admissible_eq_bot_or_top N with rfl | rfl
    · have h0 : (⊥ : Admissible Q).toSubgroup = ⊥ := rfl
      rw [h0, ← cayleyKernel_def, hf]; exact (disRelCon_bot |> congrArg Admissible.toSubgroup)
    · rw [Admissible.toSubgroup_top, hcon_top]; rfl

end SecondGaloisConnection

/-! ### Part 4 of Section 2: Counterexamples and `Thm \ref{CDSg vs CDOs}` -/

section CounterexamplesAndMainTheorems

/-- Six-element idempotent left quasigroup on `Fin 2 × ZMod 3` with `(i, a) * (j, b) =
(j, 2 * b - a + δ(i, j))` where `δ(1, 0) = 1`, refuting `Cor \ref{factor of FG 2}` and the
`(i) → (ii)`, `(i) → (iii)` directions of `Thm \ref{CDSg vs CDOs}`. -/
@[ext]
structure CounterEx6 : Type where
  /-- Fiber index in `Fin 2`. -/
  fst : Fin 2
  /-- Coordinate in `ZMod 3`. -/
  snd : ZMod 3
  deriving DecidableEq, Fintype, Inhabited

namespace CounterEx6

instance instLeftQuasigroup : LeftQuasigroup CounterEx6 where
  mul x y := ⟨y.fst, 2 * y.snd - x.snd + if x.fst = 1 ∧ y.fst = 0 then 1 else 0⟩
  ldiv x y := ⟨y.fst, 2 * (y.snd + x.snd - if x.fst = 1 ∧ y.fst = 0 then 1 else 0)⟩
  mul_ldiv_cancel x y := by
    ext; · rfl
    · change 2 * (2 * (y.snd + x.snd - if x.fst = 1 ∧ y.fst = 0 then 1 else 0)) -
        x.snd + (if x.fst = 1 ∧ y.fst = 0 then 1 else 0) = y.snd
      have h2 : (2 : ZMod 3) = -1 := rfl; rw [h2]; ring
  ldiv_mul_cancel x y := by
    ext; · rfl
    · change 2 * (2 * y.snd - x.snd + (if x.fst = 1 ∧ y.fst = 0 then 1 else 0) +
        x.snd - if x.fst = 1 ∧ y.fst = 0 then 1 else 0) = y.snd
      have h2 : (2 : ZMod 3) = -1 := rfl; rw [h2]; ring

@[simp] theorem mul_fst (x y : CounterEx6) : (x * y).fst = y.fst := rfl
@[simp] theorem mul_snd (x y : CounterEx6) :
    (x * y).snd = 2 * y.snd - x.snd + (if x.fst = 1 ∧ y.fst = 0 then 1 else 0) := rfl
@[simp] theorem ldiv_fst (x y : CounterEx6) : (LeftQuasigroup.ldiv x y).fst = y.fst := rfl
@[simp] theorem ldiv_snd (x y : CounterEx6) :
    (LeftQuasigroup.ldiv x y).snd =
      2 * (y.snd + x.snd - (if x.fst = 1 ∧ y.fst = 0 then 1 else 0)) := rfl

theorem nonempty : Nonempty CounterEx6 := ⟨⟨0, 0⟩⟩

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

theorem isIdempotent : Quasigroup.IsIdempotent CounterEx6 := fun ⟨i, a⟩ ↦ by
  rcases fin2_cases i with rfl | rfl <;> ext <;> simp <;> ring

theorem isFaithful : IsFaithful CounterEx6 := by
  rw [isFaithful_iff]; intro ⟨ix, ax⟩ ⟨iy, ay⟩ hxy
  have hsnd : ax = ay := by simpa using congrArg snd (DFunLike.congr_fun hxy ⟨1, 0⟩)
  have hbump := congrArg snd (DFunLike.congr_fun hxy ⟨0, 0⟩)
  rcases fin2_cases ix with rfl | rfl <;> rcases fin2_cases iy with rfl | rfl <;>
    simp [hsnd] at hbump ⊢

/-- Fiber projection congruence `(i, a) ~ (j, b) ↔ i = j` on `CounterEx6`. -/
@[expose] def alphaProj : Con CounterEx6 :=
  Con.mk' ⟨fun x y ↦ x.fst = y.fst, ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩⟩
    (fun {_ _ _ _} _ hy ↦ hy) (fun {_ _ _ _} _ hy ↦ hy)

@[simp] theorem alphaProj_rel (x y : CounterEx6) : alphaProj x y ↔ x.fst = y.fst := Iff.rfl

theorem alphaProj_ne_bot : alphaProj ≠ ⊥ := fun h ↦ by
  have hrel : alphaProj ⟨0, 0⟩ ⟨0, 1⟩ := rfl
  rw [h, Congruence.bot_rel] at hrel; exact absurd (congrArg snd hrel) (by decide)

theorem alphaProj_ne_top : alphaProj ≠ ⊤ := fun h ↦ by
  have hrel : alphaProj ⟨0, 0⟩ ⟨1, 0⟩ := by rw [h]; trivial
  exact absurd (show (0 : Fin 2) = 1 from hrel) (by decide)

private lemma zmod3_tri (a b z : ZMod 3) (hab : a ≠ b) : z = a ∨ z = b ∨ z = 2 * b - a := by
  revert a b z hab; decide

private lemma zmod3_sq {s : ZMod 3} (hs : s ≠ 0) : s * s = 1 := by revert s hs; decide

private lemma alphaProj_le_of_zero_rel {α : Con CounterEx6} {a b : ZMod 3} (hab : a ≠ b)
    (h : α ⟨0, a⟩ ⟨0, b⟩) : alphaProj ≤ α := by
  have h3 : α ⟨0, a⟩ ⟨0, 2 * b - a⟩ := by
    have hm := α.mul_equiv (α.refl ⟨0, a⟩) h
    have he1 : (⟨0, a⟩ : CounterEx6) * ⟨0, a⟩ = ⟨0, a⟩ := isIdempotent ⟨0, a⟩
    have he2 : (⟨0, a⟩ : CounterEx6) * ⟨0, b⟩ = ⟨0, 2 * b - a⟩ := by ext <;> simp
    rwa [he1, he2] at hm
  have hmem : ∀ z : ZMod 3, α ⟨0, a⟩ ⟨0, z⟩ := fun z ↦ by
    rcases zmod3_tri a b z hab with rfl | rfl | rfl <;> [exact α.refl _; exact h; exact h3]
  have h0 : ∀ x y : ZMod 3, α ⟨0, x⟩ ⟨0, y⟩ := fun x y ↦ α.trans (α.symm (hmem x)) (hmem y)
  have h1 : ∀ x y : ZMod 3, α ⟨1, x⟩ ⟨1, y⟩ := fun x y ↦ by
    have hm := α.mul_equiv (h0 (-x) (-y)) (α.refl ⟨1, 0⟩)
    have he : ∀ u : ZMod 3, (⟨0, -u⟩ : CounterEx6) * ⟨1, 0⟩ = ⟨1, u⟩ := fun u ↦ by ext <;> simp
    rwa [he x, he y] at hm
  intro ⟨i, x⟩ ⟨j, y⟩ hxy; obtain rfl : i = j := hxy
  rcases fin2_cases i with rfl | rfl <;> [exact h0 x y; exact h1 x y]

theorem con_eq_bot_or_alphaProj_or_top (α : Con CounterEx6) :
    α = ⊥ ∨ α = alphaProj ∨ α = ⊤ := by
  by_cases hle : α ≤ alphaProj
  · by_cases hbot : α = ⊥
    · exact Or.inl hbot
    · right; left; refine le_antisymm hle ?_
      have hex : ∃ x y : CounterEx6, α x y ∧ x ≠ y := by
        by_contra hn; push Not at hn; apply hbot; ext x y; exact ⟨hn x y, fun h ↦ h ▸ α.refl x⟩
      obtain ⟨⟨i, a⟩, ⟨j, b⟩, hxy, hne⟩ := hex; obtain rfl : i = j := hle hxy
      have hab : a ≠ b := fun h ↦ hne (congrArg (mk i) h)
      rcases fin2_cases i with rfl | rfl
      · exact alphaProj_le_of_zero_rel hab hxy
      · have hm := α.mul_equiv hxy (α.refl ⟨0, 0⟩)
        have he : ∀ u : ZMod 3, (⟨1, u⟩ : CounterEx6) * ⟨0, 0⟩ = ⟨0, -u + 1⟩ := fun u ↦ by
          ext <;> simp
        rw [he a, he b] at hm
        exact alphaProj_le_of_zero_rel
          (fun h ↦ hab (by simpa using congrArg (fun z : ZMod 3 ↦ -(z - 1)) h)) hm
  · right; right; refine eq_top_iff.mpr ?_
    have hex : ∃ x y : CounterEx6, α x y ∧ x.fst ≠ y.fst := by
      by_contra hn; push Not at hn; exact hle hn
    obtain ⟨⟨i, a⟩, ⟨j, b⟩, hxy, hne⟩ := hex
    have h01 : ∃ a' b' : ZMod 3, α ⟨0, a'⟩ ⟨1, b'⟩ := by
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · exact (hne rfl).elim
      · exact ⟨a, b, hxy⟩
      · exact ⟨b, a, α.symm hxy⟩
      · exact (hne rfl).elim
    obtain ⟨a', b', h01'⟩ := h01
    have hproj : alphaProj ≤ α := by
      by_cases heq : (-a' : ZMod 3) = -b' + 1
      · have hm := α.mul_equiv (α.mul_equiv h01' (α.refl ⟨1, 0⟩)) (α.refl ⟨0, 0⟩)
        have he0 : ((⟨0, a'⟩ : CounterEx6) * ⟨1, 0⟩) * ⟨0, 0⟩ = ⟨0, a' + 1⟩ := by ext <;> simp
        have he1 : ((⟨1, b'⟩ : CounterEx6) * ⟨1, 0⟩) * ⟨0, 0⟩ = ⟨0, b' + 1⟩ := by ext <;> simp
        rw [he0, he1] at hm
        exact alphaProj_le_of_zero_rel (fun h ↦ by
          have hab : a' = b' := add_right_cancel h
          subst hab; exact absurd (by simpa using congrArg (· + a') heq : (0 : ZMod 3) = 1)
            (by decide)) hm
      · have hm := α.mul_equiv h01' (α.refl ⟨0, 0⟩)
        have he0 : (⟨0, a'⟩ : CounterEx6) * ⟨0, 0⟩ = ⟨0, -a'⟩ := by ext <;> simp
        have he1 : (⟨1, b'⟩ : CounterEx6) * ⟨0, 0⟩ = ⟨0, -b' + 1⟩ := by ext <;> simp
        rw [he0, he1] at hm; exact alphaProj_le_of_zero_rel heq hm
    have hall : ∀ z : CounterEx6, α z ⟨0, a'⟩ := fun ⟨iz, az⟩ ↦ by
      rcases fin2_cases iz with rfl | rfl
      · exact hproj rfl
      · exact α.trans (hproj (show alphaProj ⟨1, az⟩ ⟨1, b'⟩ from rfl)) (α.symm h01')
    exact fun x y _ ↦ α.trans (hall x) (α.symm (hall y))

private def dispShift (t₀ t₁ : ZMod 3) : Equiv.Perm CounterEx6 where
  toFun x := ⟨x.fst, x.snd + if x.fst = 0 then t₀ else t₁⟩
  invFun x := ⟨x.fst, x.snd - if x.fst = 0 then t₀ else t₁⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

@[simp] private lemma dispShift_apply (t₀ t₁ : ZMod 3) (x : CounterEx6) :
    dispShift t₀ t₁ x = ⟨x.fst, x.snd + if x.fst = 0 then t₀ else t₁⟩ := rfl

private lemma dispShift_zero : dispShift 0 0 = 1 := by ext ⟨i, b⟩ <;> simp

private lemma dispShift_mul (s₀ s₁ t₀ t₁ : ZMod 3) :
    dispShift s₀ s₁ * dispShift t₀ t₁ = dispShift (s₀ + t₀) (s₁ + t₁) := by
  ext ⟨i, b⟩; · rfl
  · rcases fin2_cases i with rfl | rfl <;> simp <;> ring

private lemma dispShift_inv (t₀ t₁ : ZMod 3) :
    (dispShift t₀ t₁)⁻¹ = dispShift (-t₀) (-t₁) :=
  (mul_eq_one_iff_eq_inv.mp
    (by rw [dispShift_mul, neg_add_cancel, neg_add_cancel, dispShift_zero])).symm

private lemma dispShift_inj {s₀ s₁ t₀ t₁ : ZMod 3}
    (h : dispShift s₀ s₁ = dispShift t₀ t₁) : s₀ = t₀ ∧ s₁ = t₁ :=
  ⟨by simpa using congrArg snd (Equiv.Perm.congr_fun h ⟨0, 0⟩),
   by simpa using congrArg snd (Equiv.Perm.congr_fun h ⟨1, 0⟩)⟩

private lemma dispShift_zmod_pow (u : lmlt CounterEx6) (a b : ZMod 3) (hu : u.1 = dispShift a b)
    (m : ZMod 3) : (u ^ m.val).1 = dispShift (m * a) (m * b) := by
  have hpow : ∀ n : ℕ, (u ^ n).1 = dispShift (n * a) (n * b) := fun n ↦ by
    induction n with
    | zero => simpa using dispShift_zero.symm
    | succ n ih =>
      rw [pow_succ, Subgroup.coe_mul, ih, hu, dispShift_mul]
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [hpow m.val, ZMod.natCast_zmod_val]

private lemma leftMulGen_mul_inv_eq_dispShift (x y : CounterEx6) :
    (leftMulGen x * (leftMulGen y)⁻¹).1 =
      dispShift (y.snd - x.snd + (if x.fst = 1 then 1 else 0) - if y.fst = 1 then 1 else 0)
        (y.snd - x.snd) := by
  have h2 : (2 : ZMod 3) = -1 := rfl
  ext ⟨j, b⟩; · rfl
  · change (x * LeftQuasigroup.ldiv y ⟨j, b⟩).snd = _
    rcases fin2_cases j with rfl | rfl
    · rcases fin2_cases x.fst with hx | hx <;> rcases fin2_cases y.fst with hy | hy <;>
        simp [hx, hy, h2] <;> ring
    · simp [h2]; ring

private lemma conj_dispShift_lmlt (k : lmlt CounterEx6) :
    (∀ t₀ t₁ : ZMod 3, k.1 * dispShift t₀ t₁ * (k⁻¹).1 = dispShift t₀ t₁) ∨
      (∀ t₀ t₁ : ZMod 3, k.1 * dispShift t₀ t₁ * (k⁻¹).1 = dispShift (-t₀) (-t₁)) := by
  induction k using lmlt_induction with
  | hgen u =>
    right; intro t₀ t₁; have h2 : (2 : ZMod 3) = -1 := rfl
    ext ⟨j, b⟩; · rfl
    · change (u * ⟨j, (LeftQuasigroup.ldiv u ⟨j, b⟩).snd + if j = 0 then t₀ else t₁⟩).snd = _
      rcases fin2_cases j with rfl | rfl <;> simp [h2] <;> ring
  | hone => left; intro _ _; simp
  | hmul a b iha ihb =>
    have hassoc : ∀ t₀ t₁ : ZMod 3, (a * b).1 * dispShift t₀ t₁ * ((a * b)⁻¹).1 =
        a.1 * (b.1 * dispShift t₀ t₁ * (b⁻¹).1) * (a⁻¹).1 := fun _ _ ↦ by
      simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc]
    rcases iha with ha | ha <;> rcases ihb with hb | hb
    · left; intro t₀ t₁; rw [hassoc, hb, ha]
    · right; intro t₀ t₁; rw [hassoc, hb, ha]
    · right; intro t₀ t₁; rw [hassoc, hb, ha]
    · left; intro t₀ t₁; rw [hassoc, hb, ha, neg_neg, neg_neg]
  | hinv a iha =>
    have hc : ∀ s₀ s₁ t₀ t₁ : ZMod 3, a.1 * dispShift s₀ s₁ * (a⁻¹).1 = dispShift t₀ t₁ →
        (a⁻¹).1 * dispShift t₀ t₁ * ((a⁻¹)⁻¹).1 = dispShift s₀ s₁ := fun s₀ s₁ t₀ t₁ h ↦ by
      have ha1 : (a⁻¹).1 * a.1 = 1 := by rw [← Subgroup.coe_mul, inv_mul_cancel]; rfl
      rw [inv_inv, ← h]
      calc (a⁻¹).1 * (a.1 * dispShift s₀ s₁ * (a⁻¹).1) * a.1
          = ((a⁻¹).1 * a.1) * dispShift s₀ s₁ * ((a⁻¹).1 * a.1) := by simp only [mul_assoc]
        _ = dispShift s₀ s₁ := by rw [ha1, one_mul, mul_one]
    rcases iha with ha | ha
    · left; intro t₀ t₁; exact hc t₀ t₁ t₀ t₁ (ha t₀ t₁)
    · right; intro t₀ t₁; exact hc (-t₀) (-t₁) t₀ t₁ (by simpa [neg_neg] using ha (-t₀) (-t₁))

private lemma disRel_dispShift_subset {r : CounterEx6 → CounterEx6 → Prop}
    {P : ZMod 3 → ZMod 3 → Prop} (h0 : P 0 0)
    (hadd : ∀ a₀ a₁ b₀ b₁, P a₀ a₁ → P b₀ b₁ → P (a₀ + b₀) (a₁ + b₁))
    (hneg : ∀ a₀ a₁, P a₀ a₁ → P (-a₀) (-a₁))
    (hgen : ∀ x y, r x y → ∃ t₀ t₁, (leftMulGen x * (leftMulGen y)⁻¹).1 = dispShift t₀ t₁ ∧ P t₀ t₁)
    {g : lmlt CounterEx6} (hg : g ∈ disRel r) :
    ∃ t₀ t₁ : ZMod 3, g.1 = dispShift t₀ t₁ ∧ P t₀ t₁ := by
  rw [disRel_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem _ hm =>
    rcases hm with ⟨k, x, y, hxy, rfl⟩; obtain ⟨t₀, t₁, heq, hp⟩ := hgen x y hxy
    change ∃ s₀ s₁, k.1 * (leftMulGen x * (leftMulGen y)⁻¹).1 * (k⁻¹).1 = dispShift s₀ s₁ ∧ P s₀ s₁
    rcases conj_dispShift_lmlt k with hk | hk
    · exact ⟨t₀, t₁, by rw [heq, hk], hp⟩
    · exact ⟨-t₀, -t₁, by rw [heq, hk], hneg t₀ t₁ hp⟩
  | one => exact ⟨0, 0, dispShift_zero.symm, h0⟩
  | mul _ _ _ _ iha ihb =>
    obtain ⟨s₀, s₁, ha, hpa⟩ := iha; obtain ⟨t₀, t₁, hb, hpb⟩ := ihb
    exact ⟨s₀ + t₀, s₁ + t₁, by rw [Subgroup.coe_mul, ha, hb, dispShift_mul], hadd _ _ _ _ hpa hpb⟩
  | inv _ _ iha =>
    obtain ⟨t₀, t₁, ha, hp⟩ := iha
    exact ⟨-t₀, -t₁, by rw [Subgroup.coe_inv, ha, dispShift_inv], hneg _ _ hp⟩

private lemma mem_dis_iff_dispShift {g : lmlt CounterEx6} :
    g ∈ dis CounterEx6 ↔ ∃ t₀ t₁ : ZMod 3, g.1 = dispShift t₀ t₁ := by
  refine ⟨fun hg ↦ ?_, fun ⟨t₀, t₁, hg⟩ ↦ ?_⟩
  · obtain ⟨t₀, t₁, heq, _⟩ := disRel_dispShift_subset (P := fun _ _ ↦ True) trivial
      (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
      (fun x y _ ↦ ⟨_, _, leftMulGen_mul_inv_eq_dispShift x y, trivial⟩) hg
    exact ⟨t₀, t₁, heq⟩
  · let u := leftMulGen (⟨0, 0⟩ : CounterEx6) * (leftMulGen (⟨0, t₁⟩ : CounterEx6))⁻¹
    let v := leftMulGen (⟨1, 0⟩ : CounterEx6) * (leftMulGen (⟨0, 0⟩ : CounterEx6))⁻¹
    have hu_eq : u.1 = dispShift t₁ t₁ := by
      simpa [u] using leftMulGen_mul_inv_eq_dispShift ⟨0, 0⟩ ⟨0, t₁⟩
    have hv_eq : v.1 = dispShift 1 0 := by
      simpa [v] using leftMulGen_mul_inv_eq_dispShift ⟨1, 0⟩ ⟨0, 0⟩
    have heqv : u * v ^ (t₀ - t₁).val = g := Subtype.ext (by
      rw [Subgroup.coe_mul, hu_eq, dispShift_zmod_pow v 1 0 hv_eq (t₀ - t₁), mul_one, mul_zero,
        dispShift_mul, add_sub_cancel, add_zero, hg])
    rw [← heqv]; exact (dis CounterEx6).mul_mem (leftMulGen_mul_inv_mem_disRel trivial)
      ((dis CounterEx6).pow_mem (leftMulGen_mul_inv_mem_disRel trivial) _)

private lemma disRel_alphaProj_mem_iff {g : lmlt CounterEx6} :
    g ∈ disRel alphaProj ↔ ∃ s : ZMod 3, g.1 = dispShift s s := by
  refine ⟨fun hg ↦ ?_, fun ⟨s, hg⟩ ↦ ?_⟩
  · obtain ⟨t₀, t₁, heq, hdiag⟩ := disRel_dispShift_subset (P := fun a b ↦ a = b) rfl
      (fun _ _ _ _ h1 h2 ↦ by rw [h1, h2]) (fun _ _ h ↦ by rw [h])
      (fun x y (hxy : x.fst = y.fst) ↦ ⟨y.snd - x.snd, y.snd - x.snd, by
        rw [leftMulGen_mul_inv_eq_dispShift, hxy, add_sub_cancel_right], rfl⟩) hg
    exact ⟨t₁, hdiag ▸ heq⟩
  · let u := leftMulGen (⟨0, 0⟩ : CounterEx6) * (leftMulGen (⟨0, 1⟩ : CounterEx6))⁻¹
    have hu_eq : u.1 = dispShift 1 1 := by
      simpa [u] using leftMulGen_mul_inv_eq_dispShift ⟨0, 0⟩ ⟨0, 1⟩
    have heq : u ^ s.val = g := Subtype.ext (by rw [dispShift_zmod_pow u 1 1 hu_eq s, mul_one, hg])
    rw [← heq]
    exact (disRel alphaProj).pow_mem
      (leftMulGen_mul_inv_mem_disRel (r := ⇑alphaProj) (x := ⟨0, 0⟩) (y := ⟨0, 1⟩) rfl) s.val

private lemma admissible_eq_bot_or_disRel_or_top (N : Admissible CounterEx6) :
    N = ⊥ ∨ N = disRelCon alphaProj ∨ N = ⊤ := by
  by_cases hle : N ≤ disRelCon alphaProj
  · by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · right; left; refine le_antisymm hle ?_
      have hex : ∃ g ∈ N, g ≠ 1 := by
        by_contra hn; push Not at hn; apply hbot; apply Admissible.ext; intro g
        exact ⟨fun hg ↦ Subgroup.mem_bot.mpr (hn g hg), fun hg ↦
          (Subgroup.mem_bot.mp hg).symm ▸ N.toSubgroup.one_mem⟩
      obtain ⟨g, hgN, hg1⟩ := hex
      obtain ⟨s, hs⟩ := disRel_alphaProj_mem_iff.mp (hle hgN)
      have hs0 : s ≠ 0 := fun h0 ↦ hg1 (Subtype.ext (by rw [hs, h0, dispShift_zero]; rfl))
      let w₁ := g ^ s.val
      have hw₁N : w₁ ∈ N := N.toSubgroup.pow_mem hgN _
      have hw₁ : w₁.1 = dispShift 1 1 := by rw [dispShift_zmod_pow g s s hs s, zmod3_sq hs0]
      intro g' hg'; obtain ⟨t, ht⟩ := disRel_alphaProj_mem_iff.mp hg'
      have heq : w₁ ^ t.val = g' :=
        Subtype.ext (by rw [dispShift_zmod_pow w₁ 1 1 hw₁ t, mul_one, ht])
      rw [← heq]; exact N.toSubgroup.pow_mem hw₁N _
  · right; right; refine eq_top_iff.mpr ?_
    have hex : ∃ g ∈ N, g ∉ disRel alphaProj := by
      by_contra hn; push Not at hn; exact hle fun g hg ↦ hn g hg
    obtain ⟨g, hgN, hg_not⟩ := hex
    obtain ⟨t₀, t₁, hg_shift⟩ := mem_dis_iff_dispShift.mp (N.le_dis hgN)
    have hne : t₀ ≠ t₁ := fun heq ↦
      hg_not (disRel_alphaProj_mem_iff.mpr ⟨t₁, by rw [hg_shift, ← heq]⟩)
    have hdiag : ∃ s : ZMod 3, s ≠ 0 ∧ ∃ u ∈ N, u.1 = dispShift s s := by
      by_cases ht0 : t₀ = 0
      · have ht1 : t₁ ≠ 0 := fun h ↦ hne (ht0.trans h.symm)
        exact ⟨-t₁, neg_ne_zero.mpr ht1, leftMulGen ⟨1, t₁⟩ * (leftMulGen ⟨1, 0⟩)⁻¹,
          N.orbit_le_cayley ⟨g, hgN, by rw [hg_shift]; ext <;> simp⟩,
          by simpa using leftMulGen_mul_inv_eq_dispShift ⟨1, t₁⟩ ⟨1, 0⟩⟩
      · exact ⟨-t₀, neg_ne_zero.mpr ht0, leftMulGen ⟨0, t₀⟩ * (leftMulGen ⟨0, 0⟩)⁻¹,
          N.orbit_le_cayley ⟨g, hgN, by rw [hg_shift]; ext <;> simp⟩,
          by simpa using leftMulGen_mul_inv_eq_dispShift ⟨0, t₀⟩ ⟨0, 0⟩⟩
    obtain ⟨s, hs0, u, huN, hu⟩ := hdiag
    let w₁ := u ^ s.val
    have hw₁N : w₁ ∈ N := N.toSubgroup.pow_mem huN _
    have hw₁ : w₁.1 = dispShift 1 1 := by rw [dispShift_zmod_pow u s s hu s, zmod3_sq hs0]
    let d := g * w₁ ^ (-t₁).val
    have hdN : d ∈ N := N.toSubgroup.mul_mem hgN (N.toSubgroup.pow_mem hw₁N _)
    have hd : d.1 = dispShift (t₀ - t₁) 0 := by
      rw [Subgroup.coe_mul, hg_shift, dispShift_zmod_pow w₁ 1 1 hw₁ (-t₁), mul_one,
        dispShift_mul, add_neg_cancel, ← sub_eq_add_neg]
    let w₀ := d ^ (t₀ - t₁).val
    have hw₀N : w₀ ∈ N := N.toSubgroup.pow_mem hdN _
    have hw₀ : w₀.1 = dispShift 1 0 := by
      rw [dispShift_zmod_pow d (t₀ - t₁) 0 hd (t₀ - t₁), zmod3_sq (sub_ne_zero.mpr hne), mul_zero]
    intro g' hg'; obtain ⟨a, b, hg'⟩ := mem_dis_iff_dispShift.mp hg'
    have heq : w₁ ^ b.val * w₀ ^ (a - b).val = g' := Subtype.ext (by
      rw [Subgroup.coe_mul, dispShift_zmod_pow w₁ 1 1 hw₁ b,
        dispShift_zmod_pow w₀ 1 0 hw₀ (a - b), dispShift_mul]; simp [hg'])
    rw [← heq]
    exact N.toSubgroup.mul_mem (N.toSubgroup.pow_mem hw₁N _) (N.toSubgroup.pow_mem hw₀N _)

theorem hasCDSg : HasCDSg CounterEx6 := by
  rw [hasCDSg_iff_bijective_and_eq]
  have hcay_proj : cayleySetoid (disRel alphaProj) = alphaProj.toSetoid := by
    ext ⟨ix, ax⟩ ⟨iy, ay⟩; rw [cayleySetoid_rel, disRel_alphaProj_mem_iff]
    refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun (hxy : ix = iy) ↦ ⟨ay - ax, by
      rw [leftMulGen_mul_inv_eq_dispShift, hxy]; simp⟩⟩
    rw [leftMulGen_mul_inv_eq_dispShift] at hs; obtain ⟨h0, h1⟩ := dispShift_inj hs
    rcases fin2_cases ix with rfl | rfl <;> rcases fin2_cases iy with rfl | rfl <;>
      simp [← h1] at h0 ⊢
  have hcay_top : cayleySetoid (dis CounterEx6) = ⊤ := eq_top_iff.mpr (le_cayleySetoid_disRel ⊤)
  refine ⟨fun N ↦ ?_, fun α ↦ ?_, fun N ↦ ?_⟩
  · rcases admissible_eq_bot_or_disRel_or_top N with rfl | rfl | rfl
    · exact ⟨⊥, by rw [Admissible.toSubgroup_bot, ← cayleyKernel_def, isFaithful]; rfl⟩
    · exact ⟨alphaProj, hcay_proj.symm⟩
    · exact ⟨⊤, hcay_top.symm⟩
  · rcases con_eq_bot_or_alphaProj_or_top α with rfl | rfl | rfl
    · have : disRel (⊥ : Con CounterEx6) = ⊥ := disRelCon_bot |> congrArg Admissible.toSubgroup
      rw [this, ← cayleyKernel_def, isFaithful]; rfl
    · exact hcay_proj
    · exact hcay_top
  · rcases admissible_eq_bot_or_disRel_or_top N with rfl | rfl | rfl
    · rw [Admissible.toSubgroup_bot, ← cayleyKernel_def, isFaithful]
      exact (disRelCon_bot |> congrArg Admissible.toSubgroup)
    · ext g; change g ∈ disRel (cayleySetoid (disRel alphaProj)) ↔ g ∈ disRel alphaProj
      rw [hcay_proj]; rfl
    · rw [Admissible.toSubgroup_top, hcay_top]; rfl

private lemma not_orbit_dis_01 : ¬ orbitSetoid (dis CounterEx6) ⟨0, 0⟩ ⟨1, 0⟩ := by
  rintro ⟨g, hg, heq⟩; obtain ⟨t₀, t₁, hshift⟩ := mem_dis_iff_dispShift.mp hg
  have hfst := congrArg fst heq
  rw [show g.1 ⟨1, 0⟩ = dispShift t₀ t₁ ⟨1, 0⟩ from DFunLike.congr_fun hshift ⟨1, 0⟩] at hfst
  simp only [dispShift_apply] at hfst; exact absurd hfst (by decide)

theorem not_isConnectedBy_dis : ¬ IsConnectedBy CounterEx6 (dis CounterEx6) := fun hc ↦
  not_orbit_dis_01 (isConnectedBy_iff.mp hc ⟨0, 0⟩ ⟨1, 0⟩)

theorem not_hasCDOs : ¬ HasCDOs CounterEx6 := fun h ↦ not_isConnectedBy_dis h.isConnectedBy_dis

/-- Explicit isomorphism `Quot alphaProj ≃* ProjTwo`. -/
noncomputable def quotAlphaProjEquivProjTwo : Quot alphaProj ≃* ProjTwo :=
  let f : CounterEx6 →ₙ* ProjTwo := ⟨fun x ↦ ⟨x.fst⟩, fun _ _ ↦ rfl⟩
  have hker : Con.ker f = alphaProj := Congruence.ext fun x y ↦ by simp [f, ProjTwo.ext_iff]
  hker ▸ quotKerEquivOfSurjective f fun ⟨i⟩ ↦ ⟨⟨i, 0⟩, rfl⟩

theorem not_isSharp : ¬ IsSharp CounterEx6 := fun hs ↦
  alphaProj_ne_top (hs alphaProj ⊤ le_top fun q₁ q₂ _ ↦ by
    rw [cayleyKernel_rel_iff_forall]; intro q₃; apply quotAlphaProjEquivProjTwo.injective
    simp only [map_mul, ProjTwo.mul_def])

theorem not_hasCDSg_quot_alphaProj : ¬ HasCDSg (Quot alphaProj) := fun h ↦ by
  have hf := isFaithful_of_mulEquiv quotAlphaProjEquivProjTwo h.isFaithful
  have heq : (⟨0⟩ : ProjTwo) = ⟨1⟩ := isFaithful_iff.mp hf ⟨0⟩ ⟨1⟩ (by ext z; rfl)
  exact absurd (congrArg ProjTwo.val heq) (by decide)

theorem not_forall_orbit_eq_cayleySetoid :
    ¬ (∀ N : Admissible CounterEx6,
        (orbitCongruence N).toSetoid = cayleySetoid N.toSubgroup) := fun h ↦ by
  have h01 : cayleySetoid (dis CounterEx6) ⟨0, 0⟩ ⟨1, 0⟩ :=
    le_cayleySetoid_disRel (⊤ : Con CounterEx6) trivial
  rw [← Admissible.toSubgroup_top, ← h ⊤] at h01
  exact not_orbit_dis_01 h01

theorem not_forall_disRelCon_eq_disUpperCon :
    ¬ (∀ α : Con CounterEx6, disRelCon α = disUpperCon α) := fun h ↦ by
  have htop : disUpperCon alphaProj = ⊤ := by
    apply Admissible.ext; intro g
    refine ⟨fun hg ↦ hg.1, fun hg ↦ ⟨hg, fun x ↦ ?_⟩⟩
    obtain ⟨t₀, t₁, hs⟩ := mem_dis_iff_dispShift.mp hg
    change (g.1 x).fst = x.fst
    rw [show g.1 x = dispShift t₀ t₁ x from DFunLike.congr_fun hs x]; rfl
  have hv_mem : leftMulGen (⟨1, 0⟩ : CounterEx6) * (leftMulGen (⟨0, 0⟩ : CounterEx6))⁻¹ ∈
      disRel alphaProj := by
    change _ ∈ (disRelCon alphaProj).toSubgroup
    rw [(h alphaProj).trans htop, Admissible.toSubgroup_top]
    exact leftMulGen_mul_inv_mem_disRel trivial
  obtain ⟨s, hs⟩ := disRel_alphaProj_mem_iff.mp hv_mem
  rw [leftMulGen_mul_inv_eq_dispShift] at hs
  obtain ⟨h0, h1⟩ := dispShift_inj hs
  simp only [sub_self] at h0 h1; rw [← h1] at h0; exact absurd h0 (by decide)

end CounterEx6

theorem projTwo_not_hasCDSg : ¬ HasCDSg ProjTwo := fun h ↦ by
  have hf := h.isFaithful
  have heq : (⟨0⟩ : ProjTwo) = ⟨1⟩ := isFaithful_iff.mp hf ⟨0⟩ ⟨1⟩ (by ext z; rfl)
  exact absurd (congrArg ProjTwo.val heq) (by decide)

/-- Refutation of `Corollary \ref{factor of FG 2}` (`Galois_3.tex:638-640`): `CounterEx6` has
CDSg, while its quotient `Quot CounterEx6.alphaProj ≃* ProjTwo` does not. -/
theorem refuted_factor_of_FG_2 :
    ¬ (∀ (Q : Type) [LeftQuasigroup Q], HasCDSg Q → ∀ α : Con Q, HasCDSg (Quot α)) := fun h ↦
  CounterEx6.not_hasCDSg_quot_alphaProj (h _ CounterEx6.hasCDSg CounterEx6.alphaProj)

/-- Three-element non-faithful simple Mal'cev left quasigroup with
`L 0 = L 1 = ![2, 1, 0]` and `L 2 = ![0, 2, 1]`, refuting `(ii) → (i)`, `(ii) → (iii)` of
`Thm \ref{CDSg vs CDOs}`, and Mal'cev `(i) → (ii)` of `Cor \ref{CDSg3}`. -/
@[ext]
structure NonFaithfulSimple3 : Type where
  /-- Underlying element in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq, Fintype, Inhabited

namespace NonFaithfulSimple3

instance instLeftQuasigroup : LeftQuasigroup NonFaithfulSimple3 where
  mul x y := ⟨if x.val = 2 then ![0, 2, 1] y.val else ![2, 1, 0] y.val⟩
  ldiv x y := ⟨if x.val = 2 then ![0, 2, 1] y.val else ![2, 1, 0] y.val⟩
  mul_ldiv_cancel := fun ⟨x⟩ ⟨y⟩ ↦ by fin_cases x <;> fin_cases y <;> rfl
  ldiv_mul_cancel := fun ⟨x⟩ ⟨y⟩ ↦ by fin_cases x <;> fin_cases y <;> rfl

theorem nontrivial : Nontrivial NonFaithfulSimple3 := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

theorem isSimple : IsSimple NonFaithfulSimple3 := by
  refine ⟨nontrivial, fun α ↦ ?_⟩
  have of_pairs : α ⟨0⟩ ⟨1⟩ → α ⟨0⟩ ⟨2⟩ → α = ⊤ := fun h01 h02 ↦ by
    ext ⟨a⟩ ⟨b⟩; simp only [Congruence.top_rel, iff_true]
    fin_cases a <;> fin_cases b <;> dsimp only <;>
      (first | exact α.refl _ | exact h01 | exact h02 | exact α.symm h01 | exact α.symm h02 |
        exact α.trans (α.symm h01) h02 | exact α.trans (α.symm h02) h01)
  by_cases h01 : α ⟨0⟩ ⟨1⟩
  · exact Or.inr (of_pairs h01 (α.mul_equiv (α.refl ⟨2⟩) h01))
  · by_cases h02 : α ⟨0⟩ ⟨2⟩
    · exact Or.inr (of_pairs (α.trans h02 (α.symm (α.mul_equiv h02 (α.refl ⟨1⟩)))) h02)
    · by_cases h12 : α ⟨1⟩ ⟨2⟩
      · have h20 : α ⟨2⟩ ⟨0⟩ := α.mul_equiv h12 (α.refl ⟨0⟩)
        exact Or.inr (of_pairs (α.trans (α.symm h20) (α.symm h12)) (α.symm h20))
      · left; ext ⟨a⟩ ⟨b⟩; rw [Congruence.bot_rel]
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ α.refl _⟩
        by_cases hab : a = b
        · exact congrArg mk hab
        · exfalso; have hs := α.symm h
          fin_cases a <;> fin_cases b <;> simp_all

theorem isMaltsevLQ : IsMaltsevLQ NonFaithfulSimple3 := by
  let x₀ : leftQuasigroupLanguage.Term (Fin 3) := Term.var 0
  let x₁ : leftQuasigroupLanguage.Term (Fin 3) := Term.var 1
  let x₂ : leftQuasigroupLanguage.Term (Fin 3) := Term.var 2
  let mOp (a b : leftQuasigroupLanguage.Term (Fin 3)) := Term.func LeftQuasigroupOp.mul ![a, b]
  let lOp (a b : leftQuasigroupLanguage.Term (Fin 3)) := Term.func LeftQuasigroupOp.ldiv ![a, b]
  refine ⟨lOp (mOp x₂ x₁)
    (mOp (mOp x₁ x₂) (mOp (mOp (mOp x₁ (mOp x₂ x₀)) (mOp x₀ x₂)) (mOp x₂ x₀))), fun x y ↦ ?_⟩
  simp only [mOp, lOp, x₀, x₁, x₂, Fin.isValue]; constructor <;> (revert x y; decide)

theorem isSharp : IsSharp NonFaithfulSimple3 := isMaltsevLQ.isSharp

theorem hasCDOs : HasCDOs NonFaithfulSimple3 :=
  isSimple.hasCDOs_of_cayleyKernel_ne_top fun hcay ↦ absurd
    (cayleyKernel_rel_iff_forall.mp (show cayleyKernel NonFaithfulSimple3 ⟨0⟩ ⟨2⟩ by
      rw [hcay]; trivial) ⟨0⟩) (by decide)

theorem disRelCon_eq_disUpperCon (α : Con NonFaithfulSimple3) : disRelCon α = disUpperCon α := by
  rcases isSimple.2 α with rfl | rfl <;> simp

theorem not_isFaithful : ¬ IsFaithful NonFaithfulSimple3 := fun hf ↦
  absurd (isFaithful_iff.mp hf ⟨0⟩ ⟨1⟩ (by ext ⟨z⟩; fin_cases z <;> rfl)) (by decide)

theorem not_hasCDSg : ¬ HasCDSg NonFaithfulSimple3 := fun h ↦ not_isFaithful h.isFaithful

theorem not_forall_orbit_eq_cayleySetoid :
    ¬ (∀ N : Admissible NonFaithfulSimple3,
        (orbitCongruence N).toSetoid = cayleySetoid N.toSubgroup) := fun h ↦
  not_isFaithful (by
    have hbot := h ⊥
    rw [orbitCongruence_bot, Admissible.toSubgroup_bot, ← cayleyKernel_def] at hbot
    exact hbot.symm)

end NonFaithfulSimple3

section MainEquivalences
section
variable {Q : Type*} [LeftQuasigroup Q]

/-- Sound `(iii) → (i)` direction of `Theorem \ref{CDSg vs CDOs}` (`Galois_3.tex:743`). -/
theorem cdsg_of_orbit_eq_cayley_and_disRel_eq_disUpper
    (hO : ∀ N : Admissible Q, (orbitCongruence N).toSetoid = cayleySetoid N.toSubgroup)
    (hD : ∀ α : Con Q, disRelCon α = disUpperCon α) : HasCDSg Q := by
  rw [hasCDSg_iff_bijective_and_eq]
  have h2 := ((cayley_orbit_eq_cayleySetoid_tfae Q).out 1 2).mp hO
  refine ⟨fun N ↦ ⟨orbitCongruence N, hO N⟩, fun α ↦ (h2 α).2.2.1.symm, fun N ↦ ?_⟩
  let α := orbitCongruence N
  have heq : ∀ x y : Q, cayleySetoid N.toSubgroup x y ↔ α x y := fun x y ↦
    Setoid.ext_iff.mp (hO N).symm x y
  have hdis_eq : disRel (cayleySetoid N.toSubgroup) = disRel α := by
    ext g; simp only [disRel_def, heq]
  have hN : disRelCon α = N := le_antisymm
    ((isAdmissible_iff_disRel_orbit_le.mp N.isAdmissible).2.1)
    ((hD α).symm ▸ admissible_le_disUpperCon_orbitCongruence N)
  rw [hdis_eq]; exact congrArg Admissible.toSubgroup hN

/-- Sound `(iii) → (ii)` direction of `Theorem \ref{CDSg vs CDOs}`. -/
theorem isSharp_and_hasCDOs_of_orbit_eq_cayley_and_disRel_eq_disUpper
    (hO : ∀ N : Admissible Q, (orbitCongruence N).toSetoid = cayleySetoid N.toSubgroup)
    (hD : ∀ α : Con Q, disRelCon α = disUpperCon α) : IsSharp Q ∧ HasCDOs Q := by
  have hs : IsSharp Q := IsSharp.of_orbitCongruence_eq_cayleySetoid hO
  refine ⟨hs, fun α ↦ ?_, fun N ↦ ?_⟩
  · rw [← hD α]; exact (isSharp_iff_orbit_disRel_and_disUpper.mp hs α).1
  · rw [← hD (orbitCongruence N)]
    exact le_antisymm ((isAdmissible_iff_disRel_orbit_le.mp N.isAdmissible).2.1)
      ((hD _).symm ▸ admissible_le_disUpperCon_orbitCongruence N)

/-- `Example \ref{example of CDSg}` (ii): every semiregular superconnected idempotent left
quasigroup has CDSg (`Galois_3.tex:683`), proved directly without external axioms. -/
theorem IsSemiregular.hasCDSg_of_isSuperconnected_of_isIdempotent
    (hreg : IsSemiregular Q) (hs : IsSuperconnected Q) (hid : Quasigroup.IsIdempotent Q) :
    HasCDSg Q := by
  have hO : ∀ N : Admissible Q, (orbitCongruence N).toSetoid = cayleySetoid N.toSubgroup :=
    ((cayley_orbit_eq_cayleySetoid_tfae Q).out 3 1).mp (hs.all_quot_isFaithful_of_isIdempotent hid)
  have hsharp : IsSharp Q := hs.isSharp_of_isIdempotent hid
  refine cdsg_of_orbit_eq_cayley_and_disRel_eq_disUpper hO fun α ↦
    le_antisymm (disRelCon_le_disUpperCon α) fun g ⟨hg_dis, hg_act⟩ ↦ ?_
  rcases isEmpty_or_nonempty Q with _ | ⟨⟨x⟩⟩
  · rw [show g = 1 from by ext y; exact isEmptyElim y]; exact (disRel α).one_mem
  · have horb : orbitCongruence (disRelCon α) (g.1 x) x := by
      rw [(isSharp_iff_orbit_disRel_and_disUpper.mp hsharp α).1]; exact hg_act x
    obtain ⟨d, hd, hdx⟩ := horb
    have hfix : (d⁻¹ * g).1 x = x := by
      change d⁻¹.1 (g.1 x) = x; rw [hdx]; change (d⁻¹ * d).1 x = x; rw [inv_mul_cancel]; rfl
    have h1 := isSemiregular_iff.mp hreg x (d⁻¹ * g)
      ((dis Q).mul_mem ((dis Q).inv_mem (disRel_le_dis α hd)) hg_dis) hfix
    rwa [show g = d by simpa using congrArg (d * ·) h1]

/-- Combining `HasCDSg Q` with `IsSharp Q` forces every quotient `Quot α` to be faithful. -/
theorem HasCDSg.all_quot_isFaithful_of_isSharp (hcdsg : HasCDSg Q) (hsharp : IsSharp Q)
    (α : Con Q) : IsFaithful (Quot α) := by
  obtain ⟨hcon, _, _⟩ := hasCDSg_iff_bijective_and_eq.mp hcdsg
  obtain ⟨β, hβ⟩ := hcon (disUpperCon α)
  have hαβ : α ≤ β := fun x y hxy ↦ by
    change β.toSetoid x y; rw [hβ]; exact le_cayleySetoid_disUpper α hxy
  have heq : α = β := hsharp α β hαβ fun q₁ q₂ hq ↦ by
    induction q₁ using quotInduction with | h x
    induction q₂ using quotInduction with | h y
    change quotCon hαβ (quotMk α x) (quotMk α y) at hq; rw [quotCon_rel] at hq
    change β.toSetoid x y at hq; rw [hβ] at hq; rw [cayleyKernel_quot_eq α]; exact hq
  rw [isFaithful_def, cayleyKernel_quot_eq α]; ext q₁ q₂
  induction q₁ using quotInduction with | h x
  induction q₂ using quotInduction with | h y
  simp only [quotSetoid_rel, Setoid.bot_def, quotMk_eq_iff]
  change cayleySetoid (disUpperCon α).toSubgroup x y ↔ α.toSetoid x y; rw [← hβ, ← heq]

/-- Combining `HasCDSg Q` with `IsSharp Q` yields `HasCDOs Q`. -/
theorem HasCDSg.hasCDOs_of_isSharp (hcdsg : HasCDSg Q) (hsharp : IsSharp Q) : HasCDOs Q := by
  have hO : ∀ N : Admissible Q, (orbitCongruence N).toSetoid = cayleySetoid N.toSubgroup :=
    ((cayley_orbit_eq_cayleySetoid_tfae Q).out 3 1).mp (hcdsg.all_quot_isFaithful_of_isSharp hsharp)
  have h2 := ((cayley_orbit_eq_cayleySetoid_tfae Q).out 1 2).mp hO
  obtain ⟨_, _, hdis⟩ := hasCDSg_iff_bijective_and_eq.mp hcdsg
  have hD : ∀ α : Con Q, disRelCon α = disUpperCon α := fun α ↦ by
    apply Admissible.toSubgroup_injective
    have heq : ∀ x y : Q, cayleySetoid (disUpperCon α).toSubgroup x y ↔ α x y := fun x y ↦
      Setoid.ext_iff.mp (h2 α).2.2.2.symm x y
    have hdis_eq : disRel (cayleySetoid (disUpperCon α).toSubgroup) = disRel α := by
      ext g; simp only [disRel_def, heq]
    change disRel α = (disUpperCon α).toSubgroup; rw [← hdis_eq]; exact hdis (disUpperCon α)
  exact (isSharp_and_hasCDOs_of_orbit_eq_cayley_and_disRel_eq_disUpper hO hD).2

end

/-- Sharp repair of `Theorem \ref{CDSg vs CDOs}` (`Galois_3.tex:717-744`): adding the condition
that every quotient `Quot α` is faithful makes all three properties equivalent. -/
theorem cdsg_vs_cdos_sharp_repair_tfae (Q : Type*) [LeftQuasigroup Q] :
    List.TFAE
      [HasCDSg Q ∧ ∀ α : Con Q, IsFaithful (Quot α),
       IsSharp Q ∧ HasCDOs Q ∧ ∀ α : Con Q, IsFaithful (Quot α),
       (∀ N : Admissible Q, (orbitCongruence N).toSetoid = cayleySetoid N.toSubgroup) ∧
         ∀ α : Con Q, disRelCon α = disUpperCon α] := by
  tfae_have 1 → 2 := fun ⟨hcdsg, hquot⟩ ↦ by
    have hs : IsSharp Q := IsSharp.of_orbitCongruence_eq_cayleySetoid
      (((cayley_orbit_eq_cayleySetoid_tfae Q).out 3 1).mp hquot)
    exact ⟨hs, hcdsg.hasCDOs_of_isSharp hs, hquot⟩
  tfae_have 2 → 3 := fun ⟨hs, hcdos, hquot⟩ ↦ by
    refine ⟨((cayley_orbit_eq_cayleySetoid_tfae Q).out 3 1).mp hquot, fun α ↦ ?_⟩
    have hsh := isSharp_iff_orbit_disRel_and_disUpper.mp hs α
    rw [← hcdos.2 (disRelCon α), ← hcdos.2 (disUpperCon α), hsh.1, hsh.2]
  tfae_have 3 → 1 := fun ⟨hO, hD⟩ ↦
    ⟨cdsg_of_orbit_eq_cayley_and_disRel_eq_disUpper hO hD,
      ((cayley_orbit_eq_cayleySetoid_tfae Q).out 1 3).mp hO⟩
  tfae_finish

/-- Refutation of `(i) → (ii)` in `Theorem \ref{CDSg vs CDOs}` (`Galois_3.tex:717-732`). -/
theorem refuted_cdsg_vs_cdos_i_imp_ii :
    ¬ (∀ (Q : Type) [LeftQuasigroup Q], HasCDSg Q → IsSharp Q ∧ HasCDOs Q) := fun h ↦
  CounterEx6.not_hasCDOs (h CounterEx6 CounterEx6.hasCDSg).2

/-- Refutation of `(i) → (iii)` in `Theorem \ref{CDSg vs CDOs}` (`Galois_3.tex:717-732`). -/
theorem refuted_cdsg_vs_cdos_i_imp_iii :
    ¬ (∀ (Q : Type) [LeftQuasigroup Q], HasCDSg Q →
        (∀ N : Admissible Q, (orbitCongruence N).toSetoid = cayleySetoid N.toSubgroup) ∧
          ∀ α : Con Q, disRelCon α = disUpperCon α) := fun h ↦
  CounterEx6.not_forall_orbit_eq_cayleySetoid (h CounterEx6 CounterEx6.hasCDSg).1

/-- Refutation of `(ii) → (i)` in `Theorem \ref{CDSg vs CDOs}` (`Galois_3.tex:717-732`). -/
theorem refuted_cdsg_vs_cdos_ii_imp_i :
    ¬ (∀ (Q : Type) [LeftQuasigroup Q], IsSharp Q ∧ HasCDOs Q → HasCDSg Q) := fun h ↦
  NonFaithfulSimple3.not_hasCDSg (h _ ⟨NonFaithfulSimple3.isSharp, NonFaithfulSimple3.hasCDOs⟩)

/-- Refutation of `(ii) → (iii)` in `Theorem \ref{CDSg vs CDOs}` (`Galois_3.tex:717-732`). -/
theorem refuted_cdsg_vs_cdos_ii_imp_iii :
    ¬ (∀ (Q : Type) [LeftQuasigroup Q], IsSharp Q ∧ HasCDOs Q →
        (∀ N : Admissible Q, (orbitCongruence N).toSetoid = cayleySetoid N.toSubgroup) ∧
          ∀ α : Con Q, disRelCon α = disUpperCon α) := fun h ↦
  NonFaithfulSimple3.not_forall_orbit_eq_cayleySetoid
    (h NonFaithfulSimple3 ⟨NonFaithfulSimple3.isSharp, NonFaithfulSimple3.hasCDOs⟩).1

section
variable {Q : Type*} [LeftQuasigroup Q]

/-- `Corollary \ref{CDSg3}` (superconnected idempotent case): for a superconnected idempotent left
quasigroup `Q`, `HasCDOs Q ↔ HasCDSg Q` (`Galois_3.tex:787-792`). -/
theorem hasCDOs_iff_hasCDSg_of_isSuperconnected_of_isIdempotent
    (hs : IsSuperconnected Q) (hid : Quasigroup.IsIdempotent Q) : HasCDOs Q ↔ HasCDSg Q := by
  have hsharp := hs.isSharp_of_isIdempotent hid
  have hquot := hs.all_quot_isFaithful_of_isIdempotent hid
  have hiff : (IsSharp Q ∧ HasCDOs Q ∧ ∀ α : Con Q, IsFaithful (Quot α)) ↔
      (HasCDSg Q ∧ ∀ α : Con Q, IsFaithful (Quot α)) := (cdsg_vs_cdos_sharp_repair_tfae Q).out 2 1
  exact ⟨fun hcdos ↦ (hiff.mp ⟨hsharp, hcdos, hquot⟩).1,
    fun hcdsg ↦ hcdsg.hasCDOs_of_isSharp hsharp⟩

/-- `Corollary \ref{CDSg3}` (Mal'cev `(ii) → (i)`): every Mal'cev left quasigroup having CDSg
has CDOs (`Galois_3.tex:787-792`). -/
theorem HasCDSg.hasCDOs_of_isMaltsevLQ (hm : IsMaltsevLQ Q) (hcdsg : HasCDSg Q) : HasCDOs Q :=
  hcdsg.hasCDOs_of_isSharp hm.isSharp

/-- Refutation of `Corollary \ref{CDSg3}` Mal'cev `(i) → (ii)` (`Galois_3.tex:787-792`):
`NonFaithfulSimple3` is a Mal'cev left quasigroup with CDOs but without CDSg. -/
theorem refuted_cdsg3_maltsev_cdos_imp_cdsg :
    ¬ (∀ (Q : Type) [LeftQuasigroup Q], IsMaltsevLQ Q → HasCDOs Q → HasCDSg Q) := fun h ↦
  NonFaithfulSimple3.not_hasCDSg (h _ NonFaithfulSimple3.isMaltsevLQ NonFaithfulSimple3.hasCDOs)

/-- Sharp repair of `Corollary \ref{CDSg3}` (Mal'cev case): if `Q` is Mal'cev and every quotient
of `Q` is Cayley, then `HasCDOs Q ↔ HasCDSg Q`. -/
theorem hasCDOs_iff_hasCDSg_of_isMaltsevLQ_of_all_quot_isCayley
    (hm : IsMaltsevLQ Q) (hcay : ∀ α : Con Q, IsCayley (Quot α)) : HasCDOs Q ↔ HasCDSg Q := by
  have hsharp := hm.isSharp
  have hquot : ∀ α : Con Q, IsFaithful (Quot α) := fun α ↦ by
    obtain ⟨η, hη⟩ := hcay α
    have hbot : η = ⊥ := isSharp_iff_quot_le_cayleyKernel.mp hsharp α η (le_of_eq hη)
    rw [isFaithful_def, ← hη, hbot]; rfl
  have hiff : (IsSharp Q ∧ HasCDOs Q ∧ ∀ α : Con Q, IsFaithful (Quot α)) ↔
      (HasCDSg Q ∧ ∀ α : Con Q, IsFaithful (Quot α)) := (cdsg_vs_cdos_sharp_repair_tfae Q).out 2 1
  exact ⟨fun hcdos ↦ (hiff.mp ⟨hsharp, hcdos, hquot⟩).1,
    fun hcdsg ↦ hcdsg.hasCDOs_of_isMaltsevLQ hm⟩

end
end MainEquivalences
end CounterexamplesAndMainTheorems
end Papers.arxiv_2311_14574
