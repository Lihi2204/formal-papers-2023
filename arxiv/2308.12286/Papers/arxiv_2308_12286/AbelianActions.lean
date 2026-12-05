/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. Burkhart, "Fixed point
   conditions for non-coprime actions", arXiv:2308.12286v1, https://arxiv.org/abs/2308.12286v1, DOI:
   https://doi.org/10.1017/prm.2023.96. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12286.AbelianDecomposition

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.Transfer.Crossed

/-!
# Abelian Actions and Complement Conjugacy (`arxiv-2308.12286`, Section 2)

Formalizes the universe-polymorphic results of Section 2 of Michael C. Burkhart,
*Fixed point conditions for non-coprime actions* (`arXiv:2308.12286v1`,
DOI `10.1017/prm.2023.96`):
- `isMulCoboundary₁_iff_forall_sylow`: Sylow local-to-global coboundary criterion via crossed
  transfer (`TauCeti.crossedTransfer_restrict`) and Bézout combination of Sylow indices.
- `lem_ab`: Lemma 1 (two complements of a normal abelian subgroup in a finite group
  are conjugate iff they are locally conjugate).
- `thm_ab`: Theorem 1 (fixed-point theorem for finite semidirect products `N ⋊ J`
  with `N` abelian acting transitively on `Ω`).
- `cor_ab`: Corollary 1 (global complement conjugacy from Sylow complement
  conjugacy).

## Main declarations

- `isMulCoboundary₁_iff_forall_sylow`
- `lem_ab`
- `thm_ab`
- `cor_ab`

## Source correspondence

`cohomol_decomp.tex` (Section 2: Lemma 1, Theorem 1, Corollary 1;
lines 104–133 and 198–262).
-/

public section

namespace Papers.arxiv_2308_12286

open scoped IsMulCommutative Pointwise
open groupCohomology

/-! ### 1. Sylow Local-to-Global Coboundary Descent and `lem:ab` -/

section SylowCoboundary

private theorem finset_gcd_eq_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∃ coeff : α → ℤ, ((s.gcd f : ℕ) : ℤ) = ∑ a ∈ s, coeff a * (f a : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Finset.gcd_insert]
    let u : ℤ := Nat.gcdA (f a) (s.gcd f)
    let v : ℤ := Nat.gcdB (f a) (s.gcd f)
    refine ⟨fun x ↦ if x = a then u else v * c x, ?_⟩
    rw [Finset.sum_insert ha]
    simp only [ite_true]
    have hsum : ∑ x ∈ s, (if x = a then u else v * c x) * (f x : ℤ) =
        v * ∑ x ∈ s, c x * (f x : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
      simp [hne, mul_assoc]
    rw [hsum, ← hc]
    change ((Nat.gcd (f a) (s.gcd f) : ℕ) : ℤ) = u * (f a : ℤ) + v * ((s.gcd f : ℕ) : ℤ)
    rw [Nat.gcd_eq_gcd_ab, mul_comm (f a : ℤ) u, mul_comm ((s.gcd f : ℕ) : ℤ) v]

private theorem smul_finset_prod {J N ι : Type*} [Group J] [CommGroup N]
    [MulDistribMulAction J N] (j : J) (s : Finset ι) (f : ι → N) :
    j • (∏ i ∈ s, f i) = ∏ i ∈ s, j • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, smul_mul', ih]

private theorem zpow_finset_sum {N ι : Type*} [CommGroup N] (x : N)
    (s : Finset ι) (g : ι → ℤ) : x ^ (∑ i ∈ s, g i) = ∏ i ∈ s, x ^ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

/-- A multiplicative `1`-cocycle `c : J → N` on a finite group `J` is a `1`-coboundary if and
only if its restriction to some Sylow `p`-subgroup `P : Sylow p J` is a `1`-coboundary for every
prime divisor `p ∣ |J|`. -/
theorem isMulCoboundary₁_iff_forall_sylow {J N : Type*} [Group J] [Finite J]
    [CommGroup N] [MulDistribMulAction J N] {c : J → N} (hc : IsMulCocycle₁ c) :
    IsMulCoboundary₁ c ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.card J →
        ∃ P : Sylow p J, IsMulCoboundary₁ (fun x : P ↦ c x) := by
  refine ⟨fun ⟨a, ha⟩ p _ _ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p J))
    exact ⟨P, a, fun x ↦ ha x⟩
  · by_cases h1 : Nat.card J = 1
    · have : Subsingleton J := (Nat.card_eq_one_iff_unique.mp h1).1
      have hc1 : c 1 = 1 := by
        have hmul := hc 1 1
        simpa using hmul.symm
      refine ⟨1, fun j ↦ ?_⟩
      rw [Subsingleton.elim j 1, smul_one, div_one, hc1]
    · have hgt : 1 < Nat.card J := lt_of_le_of_ne Nat.card_pos (Ne.symm h1)
      have hsne : (Nat.card J).primeFactors.Nonempty :=
        Nat.nonempty_primeFactors.mpr hgt
      let s := (Nat.card J).primeFactors
      have hex : ∀ p ∈ s, ∃ (P : Sylow p J) (w : N),
          ∀ j : J, j • w / w = c j ^ (P : Subgroup J).index := by
        intro p hp
        obtain ⟨P, b, hb⟩ :=
          h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
        let _ := Fintype.ofFinite (J ⧸ (P : Subgroup J))
        let t : J ⧸ (P : Subgroup J) → J := Quotient.out
        have ht : ∀ u : J ⧸ (P : Subgroup J),
            (QuotientGroup.mk (t u) : J ⧸ (P : Subgroup J)) = u := Quotient.out_eq'
        let β : J → N := fun j ↦ j • b / b
        have hβ : IsMulCocycle₁ β :=
          PaperLib.groupCohomology.IsMulCoboundary₁.isMulCocycle₁ ⟨b, fun _ ↦ rfl⟩
        have hres : (fun x : ↥(P : Subgroup J) ↦ c x) = fun x : ↥(P : Subgroup J) ↦ β x :=
          funext fun x ↦ (hb ⟨x.1, x.2⟩).symm
        let uc : N := ∏ u : J ⧸ (P : Subgroup J), c (t u)
        let uβ : N := ∏ u : J ⧸ (P : Subgroup J), β (t u)
        refine ⟨P, b ^ (P : Subgroup J).index * uβ / uc, fun j ↦ ?_⟩
        have htr := congrArg (fun f : ↥(P : Subgroup J) → N ↦
          TauCeti.crossedTransfer (P : Subgroup J) t ht f j) hres
        rw [TauCeti.crossedTransfer_restrict (P : Subgroup J) t ht hc j,
          TauCeti.crossedTransfer_restrict (P : Subgroup J) t ht hβ j] at htr
        have hβpow : β j ^ (P : Subgroup J).index =
            j • b ^ (P : Subgroup J).index / b ^ (P : Subgroup J).index := by
          simp only [β, div_pow, smul_pow']
        rw [hβpow, div_mul_div_comm, ← smul_mul'] at htr
        symm
        simpa only [uc, uβ, smul_div', div_div_div_comm] using eq_div_of_mul_eq' htr
      let P_p : s → Σ p : s, Sylow p.1 J := fun p ↦ ⟨p, (hex p.1 p.2).choose⟩
      let w_p : s → N := fun p ↦ (hex p.1 p.2).choose_spec.choose
      have hw_p : ∀ (p : s) (j : J), j • w_p p / w_p p = c j ^ ((P_p p).2 : Subgroup J).index :=
        fun p ↦ (hex p.1 p.2).choose_spec.choose_spec
      let idx : s → ℕ := fun p ↦ ((P_p p).2 : Subgroup J).index
      let d : ℕ := Finset.univ.gcd idx
      have hd_dvd_card : d ∣ Nat.card J := by
        obtain ⟨p₀, hp₀⟩ := hsne
        exact (Finset.gcd_dvd (Finset.mem_univ (⟨p₀, hp₀⟩ : s))).trans
          (Subgroup.index_dvd_card ((P_p ⟨p₀, hp₀⟩).2 : Subgroup J))
      have hd_ne_zero : d ≠ 0 := ne_zero_of_dvd_ne_zero Nat.card_pos.ne' hd_dvd_card
      have hd_eq_one : d = 1 := by
        by_contra hd1
        have hq_prime : d.minFac.Prime := Nat.minFac_prime hd1
        have hq_dvd_d : d.minFac ∣ d := Nat.minFac_dvd d
        have hq_mem : d.minFac ∈ s :=
          Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_d.trans hd_dvd_card, Nat.card_pos.ne'⟩
        let q : s := ⟨d.minFac, hq_mem⟩
        have hq_dvd_idx : q.1 ∣ idx q := hq_dvd_d.trans (Finset.gcd_dvd (Finset.mem_univ q))
        have : Fact q.1.Prime := ⟨hq_prime⟩
        exact ((P_p q).2).not_dvd_index hq_dvd_idx
      obtain ⟨coeff, hcoeff⟩ := finset_gcd_eq_sum (Finset.univ : Finset s) idx
      change (d : ℤ) = ∑ p : s, coeff p * (idx p : ℤ) at hcoeff
      rw [hd_eq_one, Nat.cast_one] at hcoeff
      refine ⟨∏ p : s, (w_p p) ^ coeff p, fun j ↦ ?_⟩
      calc
        j • (∏ p : s, (w_p p) ^ coeff p) / (∏ p : s, (w_p p) ^ coeff p)
          = (∏ p : s, j • (w_p p) ^ coeff p) / (∏ p : s, (w_p p) ^ coeff p) := by
              rw [smul_finset_prod]
        _ = ∏ p : s, (j • (w_p p) ^ coeff p) / ((w_p p) ^ coeff p) := by
              rw [Finset.prod_div_distrib]
        _ = ∏ p : s, (j • w_p p / w_p p) ^ coeff p := by
              refine Finset.prod_congr rfl fun p _ ↦ ?_
              rw [smul_zpow', div_zpow]
        _ = ∏ p : s, c j ^ (coeff p * (idx p : ℤ)) := by
              refine Finset.prod_congr rfl fun p _ ↦ ?_
              rw [hw_p p j, ← zpow_natCast, ← zpow_mul, mul_comm]
        _ = c j ^ (∑ p : s, coeff p * (idx p : ℤ)) := (zpow_finset_sum (c j) Finset.univ _).symm
        _ = c j := by rw [← hcoeff, zpow_one]

/-- In a finite group `G`, two complements `J` and `J'` of a normal abelian subgroup `N` are
`G`-conjugate if and only if they are locally conjugate in `G`. -/
theorem lem_ab {G : Type*} [Group G] [Finite G] {N J J' : Subgroup G}
    [N.Normal] [IsMulCommutative N] (hJ : N.IsComplement' J) (hJ' : N.IsComplement' J') :
    (∃ g : G, ConjAct.toConjAct g • J = J') ↔ LocallyConjugate G J J' := by
  constructor
  · rintro ⟨g, hg⟩
    exact LocallyConjugate.of_conj g hg
  · intro hloc
    let _ := Subgroup.conjugationAction (N := N)
    rw [PaperLib.Subgroup.IsComplement'.exists_conjAct_smul_eq_iff_isMulCoboundary₁ hJ hJ']
    let c : ↥J → ↥N := fun x ↦ PaperLib.Subgroup.IsComplement'.crossedProjectionRatio hJ hJ' (x : G)
    have hc : IsMulCocycle₁ c :=
      fun a b ↦ PaperLib.Subgroup.IsComplement'.isMulCocycle₁_crossedProjectionRatio hJ hJ' a b
    have hc_cob : IsMulCoboundary₁ c := by
      refine (isMulCoboundary₁_iff_forall_sylow hc).mpr fun p hp _ ↦ ?_
      obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow p ↥J))
      obtain ⟨P', n, hn⟩ := hloc.exists_mem_conj_of_isComplement' hJ hJ' hp P₀
      refine ⟨P₀, n, fun x ↦ ?_⟩
      dsimp only [c]
      have hxP : ((x : ↥J) : G) ∈ (P₀ : Subgroup ↥J).map J.subtype :=
        Subgroup.mem_map_of_mem J.subtype x.2
      have hconj : (n : G) * ((x : ↥J) : G) * (n : G)⁻¹ ∈ J' := by
        have hmem : ConjAct.toConjAct (n : G) • ((x : ↥J) : G) ∈
            (P' : Subgroup ↥J').map J'.subtype := by
          rw [← hn]
          exact Subgroup.smul_mem_pointwise_smul _ _ _ hxP
        exact Subgroup.map_subtype_le _ hmem
      let j' : ↥J' := ⟨(n : G) * ((x : ↥J) : G) * (n : G)⁻¹, hconj⟩
      let m : ↥N := ((x : ↥J) : G) • n / n
      have hprod : (m : G) * (j' : G) = ((x : ↥J) : G) := by
        simp only [m, j', Subgroup.coe_mul, Subgroup.coe_conjugationAction_smul,
          div_eq_mul_inv, InvMemClass.coe_inv]
        group
      have hproj' : hJ'.crossedProjection ((x : ↥J) : G) = m := by
        rw [← hprod, hJ'.crossedProjection_mul m j']
      have hproj : hJ.crossedProjection ((x : ↥J) : G) = 1 :=
        hJ.crossedProjection_coe_right (x : ↥J)
      rw [PaperLib.Subgroup.IsComplement'.crossedProjectionRatio_apply, hproj', hproj, div_one]
      rfl
    obtain ⟨a, ha⟩ := hc_cob
    refine ⟨a, fun g ↦ ?_⟩
    obtain ⟨⟨n₀, j₀⟩, hg⟩ : ∃ p : ↥N × ↥J, (p.1 : G) * (p.2 : G) = g :=
      ⟨hJ.equiv g, hJ.equiv_fst_mul_equiv_snd g⟩
    rw [← hg]
    have hsmul : ((n₀ : G) * (j₀ : G)) • a = j₀ • a := by
      rw [mul_smul, Subgroup.conjugationAction_coe_smul]
      rfl
    have hratio :
        PaperLib.Subgroup.IsComplement'.crossedProjectionRatio hJ hJ' ((n₀ : G) * (j₀ : G)) =
          c j₀ := by
      rw [(PaperLib.Subgroup.IsComplement'.isMulCocycle₁_crossedProjectionRatio hJ hJ')
          (n₀ : G) (j₀ : G),
        PaperLib.Subgroup.IsComplement'.crossedProjectionRatio_coe_eq_one hJ hJ' n₀,
        Subgroup.conjugationAction_coe_smul, mul_one]
    rw [hsmul, hratio, ha j₀]

end SylowCoboundary

/-! ### 2. Fixed-Point Theorem `thm:ab` and Corollary `cor:ab` -/

section ThmAndCorAb

private theorem card_conjAct_smul {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    Nat.card ↥(ConjAct.toConjAct g • H) = Nat.card ↥H := by
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨x, hx⟩ ↦ ⟨ConjAct.toConjAct g⁻¹ • x, by
        simpa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] using hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨ConjAct.toConjAct g • x,
        Subgroup.smul_mem_pointwise_smul x _ _ hx⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }

private theorem card_subgroupOf_le {G : Type*} [Group G] {H K : Subgroup G} (hle : H ≤ K) :
    Nat.card ↥(H.subgroupOf K) = Nat.card ↥H := by
  have he :=
    Nat.card_congr ((H.subgroupOf K).equivMapOfInjective K.subtype K.subtype_injective).toEquiv
  rw [Subgroup.map_subgroupOf_eq_of_le hle] at he
  exact he

private theorem card_sylow_map_subtype {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {H : Subgroup G} (P : Sylow p ↥H) :
    Nat.card ↥((P : Subgroup ↥H).map H.subtype) = p ^ (Nat.card ↥H).factorization p := by
  have he := (Nat.card_congr
    ((P : Subgroup ↥H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv).symm
  exact he.trans P.card_eq_multiplicity

private theorem subgroup_eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G]
    {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂) (hcard : Nat.card ↥H₁ = Nat.card ↥H₂) : H₁ = H₂ := by
  let Q := H₁.subgroupOf H₂
  have hcardQ : Nat.card ↥Q = Nat.card ↥H₂ := (card_subgroupOf_le hle).trans hcard
  have hmul := Subgroup.index_mul_card Q
  rw [hcardQ] at hmul
  have hidx : Q.index = 1 :=
    Nat.mul_right_cancel Nat.card_pos (by simpa using hmul)
  have htop : Q = ⊤ := Subgroup.index_eq_one.mp hidx
  refine le_antisymm hle fun x hx ↦ ?_
  have : (⟨x, hx⟩ : H₂) ∈ Q := by rw [htop]; trivial
  exact this

private theorem isComplement'_of_disjoint_of_card_le {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (hdisj : Disjoint A B) (hcard : Nat.card G ≤ Nat.card ↥A * Nat.card ↥B) :
    A.IsComplement' B := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj ?_
  let f : ↥A × ↥B → G := fun p ↦ (p.1 : G) * (p.2 : G)
  have hinj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
    dsimp only [f] at hab
    have hmem : (a₂⁻¹ * a₁ : G) ∈ A ⊓ B := by
      refine ⟨A.mul_mem (A.inv_mem a₂.2) a₁.2, ?_⟩
      have heq : (a₂ : G)⁻¹ * (a₁ : G) = (b₂ : G) * (b₁ : G)⁻¹ := by
        calc
          (a₂ : G)⁻¹ * (a₁ : G)
            = (a₂ : G)⁻¹ * ((a₁ : G) * (b₁ : G)) * (b₁ : G)⁻¹ := by group
          _ = (a₂ : G)⁻¹ * ((a₂ : G) * (b₂ : G)) * (b₁ : G)⁻¹ := by rw [hab]
          _ = (b₂ : G) * (b₁ : G)⁻¹ := by group
      change ((a₂ : G)⁻¹ * (a₁ : G)) ∈ B
      rw [heq]
      exact B.mul_mem b₂.2 (B.inv_mem b₁.2)
    rw [hdisj.eq_bot] at hmem
    have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
    subst ha
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hab))
  let _ := Fintype.ofFinite (↥A × ↥B)
  let _ := Fintype.ofFinite G
  have hle_card : Fintype.card (↥A × ↥B) ≤ Fintype.card G := Fintype.card_le_of_injective f hinj
  have hge_card : Fintype.card G ≤ Fintype.card (↥A × ↥B) := by
    rw [← Nat.card_prod] at hcard
    simpa [Nat.card_eq_fintype_card] using hcard
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, le_antisymm hle_card hge_card⟩).2
  ext g
  simp only [Set.mem_univ, iff_true, Set.mem_mul]
  obtain ⟨⟨a, b⟩, hab⟩ := hsurj g
  exact ⟨a, a.2, b, b.2, hab⟩

/-- If a semidirect product `N ⋊ J` of finite groups with `N` abelian acts on a nonempty set `Ω`
such that `N` acts transitively and each Sylow `p`-subgroup of `J` fixes some point of `Ω`, then
`J` fixes some point of `Ω`. -/
theorem thm_ab {J N Ω : Type*} [Group J] [Finite J] [CommGroup N] [Finite N]
    [MulDistribMulAction J N] [Nonempty Ω]
    [MulAction (N ⋊[MulDistribMulAction.toMulAut J N] J) Ω]
    (htrans : ∀ α β : Ω, ∃ n : N,
      (SemidirectProduct.inl n : N ⋊[MulDistribMulAction.toMulAut J N] J) • α = β)
    (hsyl : ∀ p : ℕ, p.Prime →
      ∃ (P : Sylow p J) (ω : Ω),
        ∀ x : P, (SemidirectProduct.inr (x : J) : N ⋊[MulDistribMulAction.toMulAut J N] J) • ω =
          ω) :
    ∃ ω : Ω, ∀ j : J,
      (SemidirectProduct.inr j : N ⋊[MulDistribMulAction.toMulAut J N] J) • ω = ω := by
  let G := N ⋊[MulDistribMulAction.toMulAut J N] J
  have : Finite G := Finite.of_equiv (N × J)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ ⟨x.left, x.right⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let N₀ : Subgroup G := (SemidirectProduct.inl : N →* G).range
  let J₀ : Subgroup G := (SemidirectProduct.inr : J →* G).range
  have hN₀_norm : N₀.Normal := by
    rw [show N₀ = (SemidirectProduct.rightHom : G →* J).ker from
      SemidirectProduct.range_inl_eq_ker_rightHom]
    exact (SemidirectProduct.rightHom : G →* J).normal_ker
  have hN₀_comm : IsMulCommutative N₀ := ⟨⟨fun x y ↦ by
    obtain ⟨a, ha⟩ := x.2
    obtain ⟨b, hb⟩ := y.2
    exact Subtype.ext (by
      simp only [Subgroup.coe_mul, ← ha, ← hb, ← map_mul, mul_comm a b])⟩⟩
  have hNJ₀ : N₀.IsComplement' J₀ := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [disjoint_iff_inf_le]
      rintro x ⟨⟨n, rfl⟩, ⟨j, hj⟩⟩
      have hn1 : n = 1 := by
        simpa using congrArg SemidirectProduct.left hj.symm
      subst hn1
      simp
    · ext x
      simp only [Set.mem_univ, iff_true, Set.mem_mul]
      refine ⟨SemidirectProduct.inl x.left, ⟨x.left, rfl⟩,
        SemidirectProduct.inr x.right, ⟨x.right, rfl⟩, ?_⟩
      exact SemidirectProduct.inl_left_mul_inr_right x
  let α : Ω := Classical.arbitrary Ω
  let Gα : Subgroup G := MulAction.stabilizer G α
  have hNGα : (N₀ : Set G) * (Gα : Set G) = Set.univ := by
    ext g
    simp only [Set.mem_univ, iff_true, Set.mem_mul]
    obtain ⟨n, hn⟩ := htrans α (g • α)
    refine ⟨SemidirectProduct.inl n, ⟨n, rfl⟩, (SemidirectProduct.inl n)⁻¹ * g, ?_, by group⟩
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    exact hn.symm
  let K : Subgroup G := N₀ ⊓ Gα
  have hK_norm : K.Normal := by
    refine ⟨fun k hk g ↦ ?_⟩
    have hg : g ∈ (N₀ : Set G) * (Gα : Set G) := hNGα ▸ Set.mem_univ g
    obtain ⟨n, hn, a, ha, rfl⟩ := Set.mem_mul.mp hg
    have hak : a * k * a⁻¹ ∈ N₀ := hN₀_norm.conj_mem k hk.1 a
    have hcomm : n * (a * k * a⁻¹) * n⁻¹ = a * k * a⁻¹ := by
      have hmul : (⟨n, hn⟩ : N₀) * ⟨a * k * a⁻¹, hak⟩ = ⟨a * k * a⁻¹, hak⟩ * ⟨n, hn⟩ :=
        hN₀_comm.is_comm.comm _ _
      have hmul' := congrArg Subtype.val hmul
      dsimp only [Subgroup.coe_mul] at hmul'
      rw [mul_assoc n (a * k * a⁻¹) n⁻¹, ← mul_assoc, hmul']
      group
    refine ⟨?_, ?_⟩
    · rw [mul_assoc (n * a) k (n * a)⁻¹]
      simpa [mul_assoc] using hN₀_norm.conj_mem k hk.1 (n * a)
    · rw [show (n * a) * k * (n * a)⁻¹ = n * (a * k * a⁻¹) * n⁻¹ by group, hcomm]
      exact Gα.mul_mem (Gα.mul_mem ha hk.2) (Gα.inv_mem ha)
  let π : G →* G ⧸ K := QuotientGroup.mk' K
  let NQ : Subgroup (G ⧸ K) := N₀.map π
  let JQ : Subgroup (G ⧸ K) := J₀.map π
  let GαQ : Subgroup (G ⧸ K) := Gα.map π
  have hNQ_norm : NQ.Normal := Subgroup.Normal.map hN₀_norm π (QuotientGroup.mk'_surjective K)
  have hNQ_comm : IsMulCommutative NQ := ⟨⟨fun x y ↦ by
    obtain ⟨a, ha, hxa⟩ := Subgroup.mem_map.mp x.2
    obtain ⟨b, hb, hyb⟩ := Subgroup.mem_map.mp y.2
    have hmul : (⟨a, ha⟩ : N₀) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ := hN₀_comm.is_comm.comm _ _
    have hmul' := congrArg Subtype.val hmul
    dsimp only [Subgroup.coe_mul] at hmul'
    exact Subtype.ext (by
      simp only [Subgroup.coe_mul, ← hxa, ← hyb, ← map_mul, hmul'])⟩⟩
  have hNJQ : NQ.IsComplement' JQ := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [disjoint_iff_inf_le]
      rintro q ⟨⟨n, hn, rfl⟩, ⟨j, hj, hnj⟩⟩
      have hker : n⁻¹ * j ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hnj, inv_mul_cancel]
      rw [QuotientGroup.ker_mk'] at hker
      have hjN : j ∈ N₀ := by
        rw [show j = n * (n⁻¹ * j) by group]
        exact N₀.mul_mem hn hker.1
      have hj1 : j = 1 := by
        have hinf : j ∈ N₀ ⊓ J₀ := ⟨hjN, hj⟩
        rwa [hNJ₀.disjoint.eq_bot] at hinf
      rw [← hnj, hj1, map_one]
      trivial
    · ext q
      simp only [Set.mem_univ, iff_true, Set.mem_mul]
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
      have hg : g ∈ (N₀ : Set G) * (J₀ : Set G) := hNJ₀.mul_eq ▸ Set.mem_univ g
      obtain ⟨n, hn, j, hj, rfl⟩ := Set.mem_mul.mp hg
      exact ⟨π n, Subgroup.mem_map_of_mem π hn, π j, Subgroup.mem_map_of_mem π hj, map_mul π n j⟩
  have hNGαQ : NQ.IsComplement' GαQ := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [disjoint_iff_inf_le]
      rintro q ⟨⟨n, hn, rfl⟩, ⟨a, ha, hna⟩⟩
      have hker : a⁻¹ * n ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, ← hna, inv_mul_cancel]
      rw [QuotientGroup.ker_mk'] at hker
      have hnGα : n ∈ Gα := by
        rw [show n = a * (a⁻¹ * n) by group]
        exact Gα.mul_mem ha hker.2
      have hnK : n ∈ K := ⟨hn, hnGα⟩
      exact (QuotientGroup.eq_one_iff n).mpr hnK
    · ext q
      simp only [Set.mem_univ, iff_true, Set.mem_mul]
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
      have hg : g ∈ (N₀ : Set G) * (Gα : Set G) := hNGα ▸ Set.mem_univ g
      obtain ⟨n, hn, a, ha, rfl⟩ := Set.mem_mul.mp hg
      exact ⟨π n, Subgroup.mem_map_of_mem π hn, π a, Subgroup.mem_map_of_mem π ha, map_mul π n a⟩
  let φ : J →* G ⧸ K := π.comp SemidirectProduct.inr
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro j hj
    have hjK : SemidirectProduct.inr j ∈ K := (QuotientGroup.eq_one_iff _).mp hj
    have hj_inf : (SemidirectProduct.inr j : G) ∈ N₀ ⊓ J₀ := ⟨hjK.1, ⟨j, rfl⟩⟩
    rw [hNJ₀.disjoint.eq_bot] at hj_inf
    exact SemidirectProduct.inr_injective hj_inf
  let eJQ : J ≃* JQ :=
    MulEquiv.ofBijective (φ.codRestrict JQ fun j ↦ Subgroup.mem_map_of_mem π ⟨j, rfl⟩)
      ⟨fun a b hab ↦ hφ_inj (congrArg Subtype.val hab), fun ⟨q, j₀, ⟨j, hj₀⟩, hjq⟩ ↦
        ⟨j, Subtype.ext (by dsimp only [MonoidHom.codRestrict_apply]; rw [← hjq, ← hj₀]; rfl)⟩⟩
  have hloc : LocallyConjugate (G ⧸ K) JQ GαQ := by
    rw [locallyConjugate_def]
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, ω, hω⟩ := hsyl p hp
    obtain ⟨n, hn⟩ := htrans ω α
    let PQ : Sylow p JQ := P.comapOfInjective eJQ.symm.toMonoidHom eJQ.symm.injective (by simp)
    have hPQ_map : (PQ : Subgroup JQ).map JQ.subtype = (P : Subgroup J).map φ := by
      ext q
      simp only [Subgroup.mem_map, Subgroup.coe_subtype, PQ,
        Sylow.coe_comapOfInjective, Subgroup.mem_comap, MulEquiv.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass]
      constructor
      · rintro ⟨y, hyP, rfl⟩
        exact ⟨eJQ.symm y, hyP, congrArg Subtype.val (eJQ.apply_symm_apply y)⟩
      · rintro ⟨j, hjP, rfl⟩
        refine ⟨eJQ j, ?_, rfl⟩
        simpa using hjP
    let n₀ : G := SemidirectProduct.inl n
    let Pconj : Subgroup (G ⧸ K) := ConjAct.toConjAct (π n₀) • (PQ : Subgroup JQ).map JQ.subtype
    have hPconj_le : Pconj ≤ GαQ := by
      intro q hq
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hPQ_map] at hq
      obtain ⟨x, hxP, hxq⟩ := hq
      have hconj_mem : n₀ * SemidirectProduct.inr x * n₀⁻¹ ∈ Gα := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← hn, inv_smul_smul,
          hω ⟨x, hxP⟩]
      have hq_eq : q = π (n₀ * SemidirectProduct.inr x * n₀⁻¹) := by
        rw [map_mul, map_mul, map_inv]
        have hxq' := congrArg (fun u ↦ ConjAct.toConjAct (π n₀) • u) hxq
        simpa [ConjAct.smul_def, mul_assoc, φ] using hxq'.symm
      rw [hq_eq]
      exact Subgroup.mem_map_of_mem π hconj_mem
    have hPconj_pg : IsPGroup p (Pconj.subgroupOf GαQ) := by
      have hpg_map : IsPGroup p ((P : Subgroup J).map φ) := P.isPGroup.map φ
      have hpg_conj : IsPGroup p Pconj := by
        rw [show Pconj = ((P : Subgroup J).map φ).map (MulAut.conj (π n₀) : _ →* _) by
          ext z
          rw [← hPQ_map, ← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv,
            Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.conj_symm_apply]
          simp [ConjAct.smul_def, mul_assoc]]
        exact hpg_map.map _
      exact hpg_conj.comap_of_injective GαQ.subtype GαQ.subtype_injective
    obtain ⟨P', hleP'⟩ := hPconj_pg.exists_le_sylow
    have hPconj_le' : Pconj ≤ (P' : Subgroup GαQ).map GαQ.subtype := fun q hq ↦
      ⟨⟨q, hPconj_le hq⟩, hleP' hq, rfl⟩
    have hcard_GαQ : Nat.card ↥GαQ = Nat.card ↥JQ :=
      Nat.mul_left_cancel Nat.card_pos (hNGαQ.card_mul_card.trans hNJQ.card_mul_card.symm)
    have hcard_eq : Nat.card ↥Pconj = Nat.card ↥((P' : Subgroup GαQ).map GαQ.subtype) := by
      rw [card_conjAct_smul, card_sylow_map_subtype PQ, card_sylow_map_subtype P', hcard_GαQ]
    exact ⟨PQ, P', π n₀, subgroup_eq_of_le_of_card_eq hPconj_le' hcard_eq⟩
  obtain ⟨gQ, hgQ⟩ := (lem_ab hNJQ hNGαQ).mpr hloc
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K gQ
  refine ⟨g⁻¹ • α, fun j ↦ ?_⟩
  have hj_mem : π (g * SemidirectProduct.inr j * g⁻¹) ∈ GαQ := by
    have hmem : ConjAct.toConjAct (π g) • π (SemidirectProduct.inr j) ∈
        ConjAct.toConjAct (π g) • JQ :=
      Subgroup.smul_mem_pointwise_smul _ _ _ (Subgroup.mem_map_of_mem π ⟨j, rfl⟩)
    rw [hgQ] at hmem
    simpa [ConjAct.smul_def, map_mul, map_inv, mul_assoc] using hmem
  obtain ⟨a, ha, hga⟩ := Subgroup.mem_map.mp hj_mem
  have hker : (g * SemidirectProduct.inr j * g⁻¹) * a⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hga, mul_inv_cancel]
  rw [QuotientGroup.ker_mk'] at hker
  have hconjGα : g * SemidirectProduct.inr j * g⁻¹ ∈ Gα := by
    rw [show g * SemidirectProduct.inr j * g⁻¹ =
        ((g * SemidirectProduct.inr j * g⁻¹) * a⁻¹) * a by group]
    exact Gα.mul_mem hker.2 ha
  rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul] at hconjGα
  have hstep := congrArg (g⁻¹ • ·) hconjGα
  simpa [mul_smul, inv_smul_smul] using hstep

private theorem exists_sylow_complement_conj_map {G : Type*} [Group G] [Finite G]
    {N J : Subgroup G} [N.Normal] (hJ : N.IsComplement' J) {p : ℕ} [Fact p.Prime]
    (S : Sylow p G)
    (hNS_card : p ^ (Nat.card ↥N).factorization p ≤ Nat.card ↥(N.subgroupOf (S : Subgroup G))) :
    ∃ (P₀ : Sylow p ↥J) (g₁ : G) (K₁ : Subgroup (S : Subgroup G)),
      (N.subgroupOf (S : Subgroup G)).IsComplement' K₁ ∧
        K₁.map (S : Subgroup G).subtype =
          ConjAct.toConjAct g₁ • (P₀ : Subgroup ↥J).map J.subtype := by
  let SSub : Subgroup G := (S : Subgroup G)
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow p ↥J))
  have hP₀_pg : IsPGroup p ((P₀ : Subgroup ↥J).map J.subtype) := P₀.isPGroup.map J.subtype
  obtain ⟨S₁, hS₁⟩ := hP₀_pg.exists_le_sylow
  obtain ⟨g₁, hg₁⟩ := MulAction.exists_smul_eq G S₁ S
  have hP₀S : ConjAct.toConjAct g₁ • (P₀ : Subgroup ↥J).map J.subtype ≤ SSub := by
    rw [show SSub = (S : Subgroup G) from rfl, ← hg₁, Sylow.coe_subgroup_smul]
    exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hS₁
  have hJ₁ : N.IsComplement' (ConjAct.toConjAct g₁ • J) :=
    PaperLib.Subgroup.IsComplement'.conjAct_smul hJ g₁
  let K₁ : Subgroup SSub := ((ConjAct.toConjAct g₁ • J) ⊓ SSub).subgroupOf SSub
  have hK₁_le :
      (ConjAct.toConjAct g₁ • (P₀ : Subgroup ↥J).map J.subtype).subgroupOf SSub ≤ K₁ := by
    intro x hx
    refine ⟨?_, x.2⟩
    obtain ⟨y, hyP, hyx⟩ := Subgroup.mem_subgroupOf.mp hx
    have hyJ : (y : G) ∈ J := Subgroup.map_subtype_le (P₀ : Subgroup ↥J) hyP
    exact Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr <| by
      simpa [← hyx, ConjAct.smul_def, mul_assoc] using hyJ
  have hcard_P₀ :
      Nat.card ↥((ConjAct.toConjAct g₁ • (P₀ : Subgroup ↥J).map J.subtype).subgroupOf SSub) =
        p ^ (Nat.card ↥J).factorization p := by
    rw [card_subgroupOf_le hP₀S, card_conjAct_smul, card_sylow_map_subtype P₀]
  have hK₁_ge : p ^ (Nat.card ↥J).factorization p ≤ Nat.card ↥K₁ :=
    hcard_P₀ ▸ Subgroup.card_le_of_le hK₁_le
  have hcard_G : Nat.card G = Nat.card ↥N * Nat.card ↥J := hJ.card_mul_card.symm
  have hS_card : Nat.card ↥SSub =
      p ^ (Nat.card ↥N).factorization p * p ^ (Nat.card ↥J).factorization p := by
    rw [show SSub = (S : Subgroup G) from rfl, S.card_eq_multiplicity, ← pow_add, hcard_G,
      Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply]
  have hdisj₁ : Disjoint (N.subgroupOf SSub) K₁ := by
    rw [disjoint_iff_inf_le]
    rintro x ⟨hxN, hxK₁⟩
    have hx_inf : (x : G) ∈ N ⊓ (ConjAct.toConjAct g₁ • J) :=
      ⟨hxN, (Subgroup.mem_subgroupOf.mp hxK₁).1⟩
    rw [hJ₁.disjoint.eq_bot] at hx_inf
    exact Subtype.ext hx_inf
  have hC₁ : (N.subgroupOf SSub).IsComplement' K₁ :=
    isComplement'_of_disjoint_of_card_le hdisj₁ (hS_card ▸ Nat.mul_le_mul hNS_card hK₁_ge)
  have hcardK₁ : Nat.card ↥K₁ = p ^ (Nat.card ↥J).factorization p := by
    refine le_antisymm ?_ hK₁_ge
    refine Nat.le_of_mul_le_mul_left ?_
      (pow_pos (Fact.out : p.Prime).pos ((Nat.card ↥N).factorization p))
    rw [← hS_card, ← hC₁.card_mul_card]
    exact Nat.mul_le_mul_right _ hNS_card
  have hK₁_eq : (ConjAct.toConjAct g₁ • (P₀ : Subgroup ↥J).map J.subtype).subgroupOf SSub = K₁ :=
    subgroup_eq_of_le_of_card_eq hK₁_le (hcard_P₀.trans hcardK₁.symm)
  have hK₁_map :
      K₁.map SSub.subtype = ConjAct.toConjAct g₁ • (P₀ : Subgroup ↥J).map J.subtype := by
    rw [← hK₁_eq]
    exact Subgroup.map_subgroupOf_eq_of_le hP₀S
  exact ⟨P₀, g₁, K₁, hC₁, hK₁_map⟩

/-- Let `G` be a finite split extension over a normal abelian subgroup `N`. If for every prime
`p` there exists a Sylow `p`-subgroup `S` of `G` such that any two complements of `N ⊓ S` in
`S` are `G`-conjugate, then any two complements of `N` in `G` are `G`-conjugate. -/
theorem cor_ab {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    [IsMulCommutative N]
    (hS : ∀ p : ℕ, p.Prime →
      ∃ S : Sylow p G, ∀ K₁ K₂ : Subgroup (S : Subgroup G),
        (N.subgroupOf (S : Subgroup G)).IsComplement' K₁ →
        (N.subgroupOf (S : Subgroup G)).IsComplement' K₂ →
        ∃ g : G, ConjAct.toConjAct g • K₁.map (S : Subgroup G).subtype =
          K₂.map (S : Subgroup G).subtype) :
    ∀ J J' : Subgroup G, N.IsComplement' J → N.IsComplement' J' →
      ∃ g : G, ConjAct.toConjAct g • J = J' := by
  intro J J' hJ hJ'
  let φ : ↥J →* MulAut ↥N :=
    N.normalizerMonoidHom.comp (Subgroup.inclusion (N.normalizer_eq_top ▸ le_top))
  let _ : MulDistribMulAction ↥J ↥N := MulDistribMulAction.compHom ↥N φ
  let e₀ : (↥N ⋊[MulDistribMulAction.toMulAut ↥J ↥N] ↥J) ≃*
      (↥N ⋊[φ] ↥J) :=
    { toFun := fun x ↦ ⟨x.left, x.right⟩
      invFun := fun x ↦ ⟨x.left, x.right⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ by ext <;> rfl }
  let e := e₀.trans (SemidirectProduct.mulEquivSubgroup hJ)
  have he_apply : ∀ x, e x = (x.left : G) * x.right := fun x ↦
    SemidirectProduct.mulEquivSubgroup_apply hJ (e₀ x)
  let _ : MulAction (↥N ⋊[MulDistribMulAction.toMulAut ↥J ↥N] ↥J) (G ⧸ J') :=
    MulAction.compHom (G ⧸ J') e.toMonoidHom
  have htrans : ∀ α β : G ⧸ J', ∃ n : ↥N,
      (SemidirectProduct.inl n : ↥N ⋊[MulDistribMulAction.toMulAut ↥J ↥N] ↥J) • α = β := by
    intro α β
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective α
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective β
    have haG : a ∈ (N : Set G) * (J' : Set G) := hJ'.mul_eq ▸ Set.mem_univ a
    have hbG : b ∈ (N : Set G) * (J' : Set G) := hJ'.mul_eq ▸ Set.mem_univ b
    obtain ⟨n₁, hn₁, j₁', hj₁', rfl⟩ := Set.mem_mul.mp haG
    obtain ⟨n₂, hn₂, j₂', hj₂', rfl⟩ := Set.mem_mul.mp hbG
    refine ⟨⟨n₂, hn₂⟩ * ⟨n₁, hn₁⟩⁻¹, ?_⟩
    change (e (SemidirectProduct.inl (⟨n₂, hn₂⟩ * ⟨n₁, hn₁⟩⁻¹))) •
        QuotientGroup.mk (n₁ * j₁') = QuotientGroup.mk (n₂ * j₂')
    have he_inl : e (SemidirectProduct.inl (⟨n₂, hn₂⟩ * ⟨n₁, hn₁⟩⁻¹)) = n₂ * n₁⁻¹ := by
      simp [he_apply]
    rw [he_inl]
    change QuotientGroup.mk ((n₂ * n₁⁻¹) * (n₁ * j₁')) = QuotientGroup.mk (n₂ * j₂')
    rw [QuotientGroup.eq]
    have hdiff : ((n₂ * n₁⁻¹) * (n₁ * j₁'))⁻¹ * (n₂ * j₂') = j₁'⁻¹ * j₂' := by group
    rw [hdiff]
    exact J'.mul_mem (J'.inv_mem hj₁') hj₂'
  have hsyl : ∀ p : ℕ, p.Prime →
      ∃ (P : Sylow p ↥J) (ω : G ⧸ J'),
        ∀ x : P, (SemidirectProduct.inr (x : ↥J) :
          ↥N ⋊[MulDistribMulAction.toMulAut ↥J ↥N] ↥J) • ω = ω := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨S, hSconj⟩ := hS p hp
    have hNS_card :
        p ^ (Nat.card ↥N).factorization p ≤ Nat.card ↥(N.subgroupOf (S : Subgroup G)) := by
      obtain ⟨QN⟩ := (inferInstance : Nonempty (Sylow p ↥N))
      have hQN_pg : IsPGroup p ((QN : Subgroup ↥N).map N.subtype) := QN.isPGroup.map N.subtype
      obtain ⟨SN, hSN⟩ := hQN_pg.exists_le_sylow
      obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G SN S
      have hQN_le_S : ConjAct.toConjAct g₀ • (QN : Subgroup ↥N).map N.subtype ≤
          (S : Subgroup G) := by
        rw [← hg₀, Sylow.coe_subgroup_smul]
        exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hSN
      have hQN_le_N : ConjAct.toConjAct g₀ • (QN : Subgroup ↥N).map N.subtype ≤ N := by
        intro x hx
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx
        have hmem := Subgroup.map_subtype_le (QN : Subgroup ↥N) hx
        simpa [ConjAct.smul_def, mul_assoc] using ‹N.Normal›.conj_mem _ hmem g₀
      have hQN_le_NS :
          (ConjAct.toConjAct g₀ • (QN : Subgroup ↥N).map N.subtype).subgroupOf (S : Subgroup G) ≤
            N.subgroupOf (S : Subgroup G) :=
        fun x hx ↦ hQN_le_N (Subgroup.mem_subgroupOf.mp hx)
      have hcard_QNS :
          Nat.card ↥((ConjAct.toConjAct g₀ • (QN : Subgroup ↥N).map N.subtype).subgroupOf
            (S : Subgroup G)) = p ^ (Nat.card ↥N).factorization p := by
        rw [card_subgroupOf_le hQN_le_S, card_conjAct_smul, card_sylow_map_subtype QN]
      rw [← hcard_QNS]
      exact Subgroup.card_le_of_le hQN_le_NS
    obtain ⟨P₀, g₁, K₁, hC₁, hK₁_map⟩ := exists_sylow_complement_conj_map hJ S hNS_card
    obtain ⟨P'₀, g₂, K₂, hC₂, hK₂_map⟩ := exists_sylow_complement_conj_map hJ' S hNS_card
    obtain ⟨g, hg⟩ := hSconj K₁ K₂ hC₁ hC₂
    rw [hK₁_map, hK₂_map] at hg
    refine ⟨P₀, QuotientGroup.mk (g₂⁻¹ * g * g₁)⁻¹, fun x ↦ ?_⟩
    change (e (SemidirectProduct.inr (x : ↥J))) •
        QuotientGroup.mk (g₂⁻¹ * g * g₁)⁻¹ = QuotientGroup.mk (g₂⁻¹ * g * g₁)⁻¹
    have he_inr : e (SemidirectProduct.inr (x : ↥J)) = ((x : ↥J) : G) := by
      simp [he_apply]
    rw [he_inr]
    change QuotientGroup.mk (((x : ↥J) : G) * (g₂⁻¹ * g * g₁)⁻¹) =
      QuotientGroup.mk (g₂⁻¹ * g * g₁)⁻¹
    rw [QuotientGroup.eq]
    have hdiff : (((x : ↥J) : G) * (g₂⁻¹ * g * g₁)⁻¹)⁻¹ * (g₂⁻¹ * g * g₁)⁻¹ =
        (g₂⁻¹ * g * g₁) * (((x : ↥J) : G)⁻¹) * (g₂⁻¹ * g * g₁)⁻¹ := by group
    rw [hdiff]
    have hx_inv : ((x : ↥J)⁻¹ : G) ∈ (P₀ : Subgroup ↥J).map J.subtype :=
      Subgroup.mem_map_of_mem J.subtype (P₀.inv_mem x.2)
    have hsmul_mem : ConjAct.toConjAct (g₂⁻¹ * g * g₁) • ((x : ↥J)⁻¹ : G) ∈
        (P'₀ : Subgroup ↥J').map J'.subtype := by
      have hm : ConjAct.toConjAct g • (ConjAct.toConjAct g₁ • ((x : ↥J)⁻¹ : G)) ∈
          ConjAct.toConjAct g₂ • (P'₀ : Subgroup ↥J').map J'.subtype := by
        rw [← hg]
        exact Subgroup.smul_mem_pointwise_smul _ _ _
          (Subgroup.smul_mem_pointwise_smul _ _ _ hx_inv)
      have hm' := Subgroup.smul_mem_pointwise_smul _ (ConjAct.toConjAct g₂⁻¹) _ hm
      simpa [map_mul, map_inv, mul_smul] using hm'
    have hJ'_mem := Subgroup.map_subtype_le (P'₀ : Subgroup ↥J') hsmul_mem
    simpa [ConjAct.smul_def, mul_assoc] using hJ'_mem
  obtain ⟨ω, hω⟩ := thm_ab htrans hsyl
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective ω
  refine ⟨g⁻¹, ?_⟩
  have hle : ConjAct.toConjAct g⁻¹ • J ≤ J' := by
    intro y hy
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, map_inv, inv_inv] at hy
    have hfix := hω ⟨ConjAct.toConjAct g • y, hy⟩
    change (e (SemidirectProduct.inr ⟨ConjAct.toConjAct g • y, hy⟩)) •
        QuotientGroup.mk g = QuotientGroup.mk g at hfix
    have he_inr : e (SemidirectProduct.inr ⟨ConjAct.toConjAct g • y, hy⟩) =
        ConjAct.toConjAct g • y := by
      simp [he_apply]
    rw [he_inr] at hfix
    change QuotientGroup.mk ((g * y * g⁻¹) * g) = QuotientGroup.mk g at hfix
    rw [QuotientGroup.eq] at hfix
    have hdiff : ((g * y * g⁻¹) * g)⁻¹ * g = y⁻¹ := by group
    rw [hdiff] at hfix
    simpa using J'.inv_mem hfix
  have hcard_eq : Nat.card ↥(ConjAct.toConjAct g⁻¹ • J) = Nat.card ↥J' := by
    have hcardJ : Nat.card ↥J = Nat.card ↥J' :=
      Nat.mul_left_cancel Nat.card_pos (hJ.card_mul_card.trans hJ'.card_mul_card.symm)
    exact (card_conjAct_smul g⁻¹ J).trans hcardJ
  exact subgroup_eq_of_le_of_card_eq hle hcard_eq

end ThmAndCorAb

end Papers.arxiv_2308_12286
