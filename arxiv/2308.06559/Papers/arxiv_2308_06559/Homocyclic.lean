module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki, Benjamin
   Sambale, "Common transversals and complements in abelian groups", arXiv:2308.06559,
   https://arxiv.org/abs/2308.06559, DOI: https://doi.org/10.1007/s10801-024-01299-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Torsion.Homocyclic
public import Mathlib.Algebra.Squarefree.Basic
public import Papers.arxiv_2308_06559.Complements

import PaperLib.GroupTheory.FiniteAbelian.MaximalCyclicQuotient
import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm

/-!
# Homocyclic Subgroups and Common Transversals

This module formalizes homocyclic groups (`IsHomocyclic`, `IsAddHomocyclic`), their primary
constant-socle-height characterization, and the sharp homocyclic common-complement and
common-transversal theorems (`cor:homocyclic`) of Section 3 of Aivazidis, Loukaki, and Sambale
(`arXiv:2308.06559`), together with proof-errata counterexamples for non-isomorphic homocyclic
subgroups of equal order:

* Homocyclic groups (`IsHomocyclic`, `IsAddHomocyclic`): direct-power definition, equivalence with
  `(Fin r → Multiplicative (ZMod n))` for finite groups, characterization via
  `AddCommGroup.HasConstantSocleHeight` and uniform $p$-socle cardinality across prime divisors,
  and nontrivial positive and negative witnesses.
* Repaired sharp homocyclic common-complement and common-transversal theorems
  (`commonComplements_sup_nonempty_of_isHomocyclic_pairwise_iso`,
  `commonTransversals_nonempty_of_isHomocyclic_pairwise_iso`,
  `commonTransversals_nonempty_finThree_of_isHomocyclic_pairwise_iso`) and unconditional
  specializations for $t \le 2$ (`commonTransversals_nonempty_of_card_le_two`) and
  squarefree order (`commonTransversals_nonempty_of_isHomocyclic_squarefree`).
* Proof-errata counterexamples (`cor_homocyclic_proof_counterexample_t_two`,
  `cor_homocyclic_proof_counterexample_t_three`) showing that non-isomorphic homocyclic
  subgroups of equal order $9$ fail the intermediate exponent, complementation, and
  common-complement claims in the published proof of `\label{cor:homocyclic}`.

## Main declarations

* `IsHomocyclic`, `IsAddHomocyclic`, `isHomocyclic_def`, `isAddHomocyclic_def`,
  `isHomocyclic_iff`, `isAddHomocyclic_iff`, `isHomocyclic_congr`, `isAddHomocyclic_congr`,
  `isHomocyclic_of_subsingleton`, `isAddHomocyclic_of_subsingleton`,
  `isHomocyclic_of_isCyclic`, `isAddHomocyclic_of_isAddCyclic`,
  `isHomocyclic_iff_exists_fin_zmod`,
  `isHomocyclic_iff_forall_prime_hasConstantSocleHeight`,
  `isHomocyclic_multiplicative_zmod_three_prod`,
  `not_isHomocyclic_multiplicative_zmod_four_prod_zmod_two`.
* `commonComplements_sup_nonempty_of_isHomocyclic_pairwise_iso`,
  `commonTransversals_nonempty_of_isHomocyclic_pairwise_iso`,
  `commonTransversals_nonempty_finThree_of_isHomocyclic_pairwise_iso`,
  `commonTransversals_nonempty_of_card_le_two`,
  `commonTransversals_nonempty_of_isHomocyclic_squarefree`.
* `cor_homocyclic_proof_counterexample_t_two`,
  `cor_homocyclic_proof_counterexample_t_three`.

## Source correspondence

* `main.tex` (`arXiv:2308.06559`):
  - Section 2 (`L220`): `IsHomocyclic`, `IsAddHomocyclic`,
    `isHomocyclic_iff_exists_fin_zmod`,
    `isHomocyclic_iff_forall_prime_hasConstantSocleHeight`.
  - `\label{cor:homocyclic}` (`L389–L411`):
    `commonComplements_sup_nonempty_of_isHomocyclic_pairwise_iso`,
    `commonTransversals_nonempty_of_isHomocyclic_pairwise_iso`,
    `commonTransversals_nonempty_finThree_of_isHomocyclic_pairwise_iso`,
    `commonTransversals_nonempty_of_card_le_two`,
    `commonTransversals_nonempty_of_isHomocyclic_squarefree`,
    `cor_homocyclic_proof_counterexample_t_two`,
    `cor_homocyclic_proof_counterexample_t_three`.

## Formalization Notes

* In `arXiv:2308.06559`, the proof of `\label{cor:homocyclic}` (`L392–L408`) assumes homocyclic
  subgroups of equal order are pairwise isomorphic when concluding $\exp(K) = \exp(A_1)$,
  complementedness of each $A_i$ in $K = \bigsqcup_i A_i$, and applicability of `\label{Thm:A}`.
  Without pairwise isomorphism, all three intermediate claims fail already for order-$9$ homocyclic
  subgroups ($C_3 \times C_3$ vs. $C_9$) in $\mathbb{Z}/9\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$
  ($t = 2$, `cor_homocyclic_proof_counterexample_t_two`) and
  $\mathbb{Z}/9\mathbb{Z} \times (\mathbb{Z}/3\mathbb{Z})^2$ ($t = 3$, $p = 3 \ge 3$,
  `cor_homocyclic_proof_counterexample_t_three`).
-/

public section

namespace Papers.arxiv_2308_06559

/-! ### Homocyclic groups (`IsHomocyclic`) -/

section Homocyclic

/-- A group $G$ is **homocyclic** if it is isomorphic to a direct product $\prod_{i \in \iota} C$
of copies of a single cyclic group $C$. -/
@[to_additive IsAddHomocyclic /-- An additive group $G$ is **homocyclic** if it is additively
isomorphic to a direct product $\prod_{i \in \iota} C$ of copies of a single cyclic additive
group $C$. -/]
def IsHomocyclic (G : Type*) [Group G] : Prop :=
  ∃ (ι C : Type) (_ : Group C) (_ : IsCyclic C), Nonempty (G ≃* (ι → C))

/-- Definitional unfolding of `IsHomocyclic`. -/
@[to_additive isAddHomocyclic_def /-- Definitional unfolding of `IsAddHomocyclic`. -/]
theorem isHomocyclic_def (G : Type*) [Group G] :
    IsHomocyclic G ↔ ∃ (ι C : Type) (_ : Group C) (_ : IsCyclic C), Nonempty (G ≃* (ι → C)) :=
  Iff.rfl

/-- Characterization of `IsHomocyclic` in terms of an isomorphic direct power of a cyclic
group. -/
@[to_additive (attr := simp, grind =) isAddHomocyclic_iff
  /-- Characterization of `IsAddHomocyclic`. -/]
theorem isHomocyclic_iff (G : Type*) [Group G] :
    IsHomocyclic G ↔ ∃ (ι C : Type) (_ : Group C) (_ : IsCyclic C), Nonempty (G ≃* (ι → C)) :=
  Iff.rfl

/-- Homocyclicity is invariant under multiplicative group isomorphism. -/
@[to_additive isAddHomocyclic_congr
  /-- Homocyclicity is invariant under additive group isomorphism. -/]
theorem isHomocyclic_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsHomocyclic G ↔ IsHomocyclic H :=
  ⟨fun ⟨ι, C, _, _, ⟨eG⟩⟩ ↦ ⟨ι, C, inferInstance, inferInstance, ⟨e.symm.trans eG⟩⟩,
    fun ⟨ι, C, _, _, ⟨eH⟩⟩ ↦ ⟨ι, C, inferInstance, inferInstance, ⟨e.trans eH⟩⟩⟩

/-- Every subsingleton group is homocyclic. -/
@[to_additive isAddHomocyclic_of_subsingleton
  /-- Every subsingleton additive group is homocyclic. -/]
theorem isHomocyclic_of_subsingleton (G : Type*) [Group G] [Subsingleton G] : IsHomocyclic G :=
  ⟨Empty, Unit, inferInstance, inferInstance,
    ⟨⟨⟨fun _ ↦ default, fun _ ↦ 1, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩,
      fun _ _ ↦ rfl⟩⟩⟩

/-- Every cyclic group is homocyclic. -/
theorem isHomocyclic_of_isCyclic (G : Type*) [Group G] (hcyc : IsCyclic G) :
    IsHomocyclic G :=
  ⟨Fin 1, Multiplicative (ZMod (Nat.card G)), inferInstance, inferInstance,
    ⟨(zmodCyclicMulEquiv hcyc).symm.trans (MulEquiv.funUnique (Fin 1) _).symm⟩⟩

/-- Every cyclic additive group is homocyclic. -/
theorem isAddHomocyclic_of_isAddCyclic (G : Type*) [AddGroup G]
    (hcyc : IsAddCyclic G) : IsAddHomocyclic G :=
  ⟨Fin 1, ZMod (Nat.card G), inferInstance, inferInstance,
    ⟨(zmodAddCyclicAddEquiv hcyc).symm.trans (AddEquiv.funUnique (Fin 1) _).symm⟩⟩

private def mulEquivSubsingletonPiEmpty (G : Type*) [Group G] [Subsingleton G] :
    G ≃* (Fin 0 → Multiplicative (ZMod 1)) :=
  ⟨⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ 1, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ funext fun i ↦ Fin.elim0 i⟩, fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩

/-- A finite group is homocyclic if and only if it is isomorphic to
`(Fin r → Multiplicative (ZMod n))` for some `r : ℕ` and `n > 0`. -/
theorem isHomocyclic_iff_exists_fin_zmod (G : Type*) [Group G] [Finite G] :
    IsHomocyclic G ↔ ∃ (r n : ℕ), 0 < n ∧ Nonempty (G ≃* (Fin r → Multiplicative (ZMod n))) := by
  refine ⟨fun ⟨ι, C, _, hCcyc, ⟨e⟩⟩ ↦ ?_, fun ⟨r, n, hn, ⟨e⟩⟩ ↦ by
    let _ : NeZero n := ⟨hn.ne'⟩
    exact ⟨Fin r, Multiplicative (ZMod n), inferInstance, inferInstance, ⟨e⟩⟩⟩
  by_cases hsub : Subsingleton C
  · have _ : Subsingleton (ι → C) := Pi.instSubsingleton
    have _ : Subsingleton G := e.toEquiv.subsingleton
    exact ⟨0, 1, Nat.one_pos, ⟨mulEquivSubsingletonPiEmpty G⟩⟩
  · have _ : Nontrivial C := not_subsingleton_iff_nontrivial.mp hsub
    have _ : Finite (ι → C) := Finite.of_equiv G e.toEquiv
    have _ : Finite ι := not_infinite_iff_finite.mp fun _ ↦ not_finite (ι → C)
    let _ := Fintype.ofFinite ι
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
    · have _ : Subsingleton (ι → C) := ⟨fun _ _ ↦ funext isEmptyElim⟩
      have _ : Subsingleton G := e.toEquiv.subsingleton
      exact ⟨0, 1, Nat.one_pos, ⟨mulEquivSubsingletonPiEmpty G⟩⟩
    · have _ : Finite C := Finite.of_injective (Function.const ι) (fun _ _ h ↦ congrFun h i₀)
      let eC := (zmodCyclicMulEquiv hCcyc).symm; let eι := Fintype.equivFin ι
      exact ⟨Fintype.card ι, Nat.card C, Nat.card_pos, ⟨e.trans ⟨⟨fun f k ↦ eC (f (eι.symm k)),
        fun g i ↦ eC.symm (g (eι i)), fun _ ↦ funext fun _ ↦ by simp,
        fun _ ↦ funext fun _ ↦ by simp⟩, fun _ _ ↦ funext fun _ ↦ map_mul eC _ _⟩⟩⟩

private theorem hasConstantSocleHeight_pi_zmod_pow {r p m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hp : p.Prime) : AddCommGroup.HasConstantSocleHeight (Fin r → ZMod (p ^ m)) p m := by
  let _ : Fact p.Prime := ⟨hp⟩; let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact (AddCommGroup.hasConstantSocleHeight_directSum_zmod_prime_pow
    (ι := Fin r) hp hm).map_addEquiv (DirectSum.addEquivProd _)

private noncomputable def primaryPiZModAddEquiv (r p n m : ℕ) (hp : p.Prime) [NeZero n]
    (hfac : n.factorization p = m) :
    AddCommGroup.primaryComponent (Fin r → ZMod n) p ≃+ (Fin r → ZMod (p ^ m)) := by
  have e3 : AddCommGroup.primaryComponent (Fin r → ZMod n) p ≃+
      (Fin r → AddCommGroup.primaryComponent (ZMod n) p) :=
    ⟨⟨fun x i ↦ ⟨x.1 i, let ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp x.2;
        AddCommGroup.mem_primaryComponent.mpr ⟨k, congrFun hk i⟩⟩,
      fun y ↦ ⟨fun i ↦ (y i).1, AddCommGroup.mem_primaryComponent.mpr <| by
        choose k hk using fun i ↦ AddCommGroup.mem_primaryComponent.mp (y i).2
        refine ⟨Finset.univ.sup k, funext fun i ↦ ?_⟩
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (Finset.mem_univ i))
        change (p ^ Finset.univ.sup k • (y i).1 : ZMod n) = 0
        rw [hd, pow_add, mul_comm, mul_nsmul', hk i, nsmul_zero]⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hcard_p : Nat.card (AddCommGroup.primaryComponent (ZMod n) p) = p ^ m := by
    rw [TauCeti.AddCommGroup.natCard_primaryComponent (ZMod n) hp, Nat.card_zmod, hfac]
  let _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  exact e3.trans (AddEquiv.piCongrRight fun _ ↦
    (zmodAddCyclicAddEquiv inferInstance).symm.trans (ZMod.ringEquivCongr hcard_p).toAddEquiv)

private lemma card_pSocle_eq_pow_pRank (A : Type*) [AddCommGroup A] [Finite A] {p : ℕ}
    (hp : p.Prime) : Nat.card (AddCommGroup.pSocle A p) = p ^ AddCommGroup.pRank A p := by
  have heq : AddCommGroup.pSocle A p = AddSubgroup.torsionBy A (p : ℤ) := by
    ext x; simp [AddCommGroup.mem_pSocle_iff]
  rw [heq, AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp]

private def additivePrimaryEquiv (H : Type*) [CommGroup H] (p : ℕ) :
    Additive (CommGroup.primaryComponent H p) ≃+ AddCommGroup.primaryComponent (Additive H) p :=
  ⟨⟨fun x ↦ ⟨Additive.ofMul x.1, x.2⟩, fun y ↦ ⟨Additive.toMul y.1, y.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Characterization of finite homocyclic abelian groups via constant socle height and uniform
$p$-rank across all prime divisors of $|G|$. -/
theorem isHomocyclic_iff_forall_prime_hasConstantSocleHeight (G : Type*) [CommGroup G] [Finite G] :
    IsHomocyclic G ↔
      ∃ r : ℕ, ∀ p : ℕ, p.Prime → p ∣ Nat.card G →
        (∃ m : ℕ, AddCommGroup.HasConstantSocleHeight
          (Additive (CommGroup.primaryComponent G p)) p m) ∧
          Nat.card (AddCommGroup.pSocle (Additive G) p) = p ^ r := by
  classical
  constructor
  · intro hhom
    obtain ⟨r, n, hn, ⟨e⟩⟩ := (isHomocyclic_iff_exists_fin_zmod G).mp hhom
    by_cases hG1 : Nat.card G ≤ 1
    · exact ⟨0, fun p hp hdvd ↦ absurd (Nat.le_of_dvd Nat.one_pos
        ((le_antisymm hG1 Nat.card_pos) ▸ hdvd)) (not_le_of_gt hp.one_lt)⟩
    push Not at hG1; have _ : NeZero n := ⟨hn.ne'⟩
    have hcard : Nat.card G = n ^ r := by rw [Nat.card_congr e.toEquiv, Nat.card_pi]; simp
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by rw [hr0, pow_zero] at hcard; omega
    refine ⟨r, fun p hp hdvd ↦ ?_⟩
    have hpn : p ∣ n := hp.dvd_of_dvd_pow (hcard ▸ hdvd)
    have hm_pos : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (hp.factorization_pos_of_dvd hn.ne' hpn).ne'
    have eAdd : Additive G ≃+ (Fin r → ZMod n) :=
      (MulEquiv.toAdditive e).trans (MulEquiv.toAdditive (MulEquiv.refl _))
    have hcard_soc : Nat.card (AddCommGroup.pSocle (Additive G) p) = p ^ r := by
      rw [card_pSocle_eq_pow_pRank _ hp, AddCommGroup.pRank_congr eAdd p, AddCommGroup.pRank_pi,
        Finset.sum_congr rfl fun _ _ ↦ AddCommGroup.pRank_zmod hp]
      simp [hpn]
    have e_prim : Additive (CommGroup.primaryComponent G p) ≃+
        (Fin r → ZMod (p ^ n.factorization p)) :=
      (additivePrimaryEquiv G p).trans ((AddEquiv.primaryComponentCongr eAdd p).trans
        (primaryPiZModAddEquiv r p n (n.factorization p) hp rfl))
    exact ⟨⟨n.factorization p,
      (hasConstantSocleHeight_pi_zmod_pow hr_pos hm_pos hp).map_addEquiv e_prim.symm⟩, hcard_soc⟩
  · rintro ⟨r, hr⟩
    by_cases hG1 : Nat.card G ≤ 1
    · have _ : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hG1
      exact isHomocyclic_of_subsingleton G
    push Not at hG1; let S := (Nat.card G).primeFactors
    choose m hm_cs using fun p : S ↦
      (hr p.1 (Nat.prime_of_mem_primeFactors p.2) (Nat.dvd_of_mem_primeFactors p.2)).1
    have hm_rk : ∀ p : S, Nat.card (AddCommGroup.pSocle (Additive G) p.1) = p.1 ^ r := fun p ↦
      (hr p.1 (Nat.prime_of_mem_primeFactors p.2) (Nat.dvd_of_mem_primeFactors p.2)).2
    let n : ℕ := ∏ p ∈ S, p ^ if hp : p ∈ S then m ⟨p, hp⟩ else 0
    have hn_pos : 0 < n := Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have _ : NeZero n := ⟨hn_pos.ne'⟩
    have hn_fac (p : ℕ) (hp : p ∈ S) : n.factorization p = m ⟨p, hp⟩ := by
      dsimp only [n]
      rw [Nat.factorization_prod (fun _ hq ↦
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero),
        Finset.sum_apply', Finset.sum_eq_single p
          (fun _ hq hqp ↦ by rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow,
            Finsupp.single_eq_of_ne hqp.symm])
          (fun hnot ↦ (hnot hp).elim)]
      rw [(Nat.prime_of_mem_primeFactors hp).factorization_pow, Finsupp.single_eq_same]; simp [hp]
    have hadd : Nonempty (Additive G ≃+ (Fin r → ZMod n)) := by
      rw [AddCommGroup.nonempty_addEquiv_iff_forall_prime_primaryComponent]; intro p hp
      by_cases hpS : p ∈ S
      · have _ : Fact p.Prime := ⟨hp⟩
        have hcs : AddCommGroup.HasConstantSocleHeight
            (Additive (CommGroup.primaryComponent G p)) p (m ⟨p, hpS⟩) := hm_cs ⟨p, hpS⟩
        have hm_ne : m ⟨p, hpS⟩ ≠ 0 := fun hm0 ↦ by
          obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p (Nat.dvd_of_mem_primeFactors hpS)
          have _ : Nontrivial (CommGroup.primaryComponent G p) := ⟨1, ⟨x, ⟨1, by
            rw [pow_one, ← hx, pow_orderOf_eq_one]⟩⟩, fun h ↦ hp.ne_one <| by
              have hx1 : x = 1 := (congrArg (fun z : CommGroup.primaryComponent G p ↦ z.1) h).symm
              rw [hx1, orderOf_one] at hx; exact hx.symm⟩
          rw [hm0] at hcs
          have _ : Subsingleton (Additive (CommGroup.primaryComponent G p)) :=
            AddCommGroup.hasConstantSocleHeight_zero_iff.mp hcs
          exact false_of_nontrivial_of_subsingleton (Additive (CommGroup.primaryComponent G p))
        let _ := AddCommGroup.instModuleZModPSocle (Additive (CommGroup.primaryComponent G p)) p
        obtain ⟨ι, b, ⟨e_d⟩⟩ := hcs.exists_basis_addEquiv_directSum_zmod hp
        have _ : NeZero (p ^ m ⟨p, hpS⟩) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have _ : Finite ι := Finite.of_injective b b.injective; let _ := Fintype.ofFinite ι
        let e_pi := e_d.symm.trans (DirectSum.addEquivProd _)
        have hrk_G : AddCommGroup.pRank (Additive G) p = Fintype.card ι := by
          have htor : AddSubgroup.torsionBy (AddCommGroup.primaryComponent (Additive G) p)
              (p : ℤ) ≃+ AddSubgroup.torsionBy (Additive G) (p : ℤ) :=
            ⟨⟨fun x ↦ ⟨x.1.1, Subtype.ext_iff.mp x.2⟩, fun y ↦ ⟨⟨y.1,
              AddCommGroup.mem_primaryComponent.mpr ⟨1, by
                have hy : (p : ℤ) • y.1 = 0 := y.2; rw [pow_one, ← natCast_zsmul]; exact hy⟩⟩,
              Subtype.ext y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
          rw [AddCommGroup.pRank_def, ← Nat.card_congr htor.toEquiv, ← AddCommGroup.pRank_def,
            AddCommGroup.pRank_congr ((additivePrimaryEquiv G p).symm.trans e_pi) p,
            AddCommGroup.pRank_pi, Finset.sum_congr rfl fun _ _ ↦ AddCommGroup.pRank_zmod hp]
          simp [dvd_pow_self p hm_ne]
        have hr_eq : Fintype.card ι = r := Nat.pow_right_injective hp.two_le <| by
          dsimp only; rw [← hrk_G, ← card_pSocle_eq_pow_pRank _ hp, hm_rk ⟨p, hpS⟩]
        let σ := (Fintype.equivFin ι).trans (Equiv.cast (congrArg Fin hr_eq))
        exact ⟨((additivePrimaryEquiv G p).symm.trans (e_pi.trans ⟨⟨fun f k ↦ f (σ.symm k),
          fun g i ↦ g (σ i), fun _ ↦ funext fun _ ↦ by simp,
          fun _ ↦ funext fun _ ↦ by simp⟩, fun _ _ ↦ rfl⟩)).trans
          (primaryPiZModAddEquiv r p n (m ⟨p, hpS⟩) hp (hn_fac p hpS)).symm⟩
      · have hndvd_G : ¬ p ∣ Nat.card G := fun hdvd ↦ hpS
          (Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩)
        have hndvd_n : ¬ p ∣ n := fun hdvd ↦ hpS <| by
          have hd_prod : ∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) →
              p ∣ (∏ q ∈ T, q ^ if hq : q ∈ S then m ⟨q, hq⟩ else 0) → p ∈ T := by
            intro T hT hdiv
            induction T using Finset.induction_on with
            | empty =>
              simp only [Finset.prod_empty, Nat.dvd_one] at hdiv; exact absurd hdiv hp.ne_one
            | insert q T hqT ih =>
              rw [Finset.prod_insert hqT] at hdiv
              rcases hp.dvd_mul.mp hdiv with hq | hrest
              · exact (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors
                  (hT q (Finset.mem_insert_self q T)))).mp (hp.dvd_of_dvd_pow hq) ▸
                  Finset.mem_insert_self q T
              · exact Finset.mem_insert_of_mem
                  (ih (fun _ hr ↦ hT _ (Finset.mem_insert_of_mem hr)) hrest)
          exact hd_prod S (fun _ h ↦ h) hdvd
        have _ : Subsingleton (AddCommGroup.primaryComponent (Additive G) p) :=
          Finite.card_le_one_iff_subsingleton.mp <| by
            rw [TauCeti.AddCommGroup.natCard_primaryComponent (Additive G) hp,
              Nat.card_congr Additive.toMul, Nat.factorization_eq_zero_of_not_dvd hndvd_G, pow_zero]
        have _ : Subsingleton (AddCommGroup.primaryComponent (Fin r → ZMod n) p) :=
          Finite.card_le_one_iff_subsingleton.mp <| by
            rw [TauCeti.AddCommGroup.natCard_primaryComponent (Fin r → ZMod n) hp, Nat.card_pi]
            simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hndvd_n (hp.dvd_of_dvd_pow h)),
              pow_zero]
        exact ⟨⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _,
          fun _ ↦ Subsingleton.elim _ _⟩, fun _ _ ↦ (add_zero 0).symm⟩⟩
    obtain ⟨eAdd⟩ := hadd
    exact (isHomocyclic_iff_exists_fin_zmod G).mpr ⟨r, n, hn_pos,
      ⟨⟨⟨fun g i ↦ Multiplicative.ofAdd (eAdd (Additive.ofMul g) i),
        fun x ↦ Additive.toMul (eAdd.symm fun i ↦ (x i).toAdd),
        fun _ ↦ by simp, fun _ ↦ by ext _; simp⟩,
        fun _ _ ↦ by ext _; exact congrFun (map_add eAdd _ _) _⟩⟩⟩

/-- Positive witness for `IsHomocyclic`:
$\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ is nontrivial and homocyclic. -/
theorem isHomocyclic_multiplicative_zmod_three_prod :
    Nontrivial (Multiplicative (ZMod 3 × ZMod 3)) ∧
      IsHomocyclic (Multiplicative (ZMod 3 × ZMod 3)) :=
  ⟨⟨1, Multiplicative.ofAdd (1, 0), by decide⟩,
    (isHomocyclic_iff_exists_fin_zmod _).mpr ⟨2, 3, by decide, ⟨⟨⟨
      fun x i ↦ if i = 0 then Multiplicative.ofAdd x.toAdd.1 else Multiplicative.ofAdd x.toAdd.2,
      fun y ↦ Multiplicative.ofAdd ((y 0).toAdd, (y 1).toAdd),
      fun _ ↦ by simp, fun _ ↦ funext fun i ↦ by fin_cases i <;> simp⟩,
      fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl⟩⟩⟩⟩

/-- Negative witness for `IsHomocyclic`:
$\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ is nontrivial and not homocyclic. -/
theorem not_isHomocyclic_multiplicative_zmod_four_prod_zmod_two :
    Nontrivial (Multiplicative (ZMod 4 × ZMod 2)) ∧
      ¬ IsHomocyclic (Multiplicative (ZMod 4 × ZMod 2)) := by
  refine ⟨⟨1, Multiplicative.ofAdd (1, 0), by decide⟩, fun h ↦ ?_⟩
  obtain ⟨r, n, hn, ⟨e⟩⟩ := (isHomocyclic_iff_exists_fin_zmod _).mp h
  have _ : NeZero n := ⟨hn.ne'⟩
  have hcard : 8 = n ^ r := by
    have h1 := Nat.card_congr e.toEquiv; rw [Nat.card_pi] at h1; simpa [Nat.card_zmod] using h1
  have hr_ge1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by rw [hr0, pow_zero] at hcard; omega
  have hn_gt1 : 1 < n := by
    by_contra hn1; have hneq : n = 1 := by omega
    rw [hneq, one_pow] at hcard; omega
  have hr_le3 : r ≤ 3 := by
    by_contra hgt; have h16 : 16 ≤ n ^ r := (show 16 = 2 ^ 4 by norm_num) ▸
      (Nat.pow_le_pow_left hn_gt1 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  interval_cases r
  · have hn8 : n = 8 := by simpa using hcard.symm
    subst hn8
    let v : Fin 1 → Multiplicative (ZMod 8) := fun _ ↦ Multiplicative.ofAdd 1
    have hpow4 : v ^ 4 ≠ 1 := by decide
    have hall : ∀ y : Multiplicative (ZMod 4 × ZMod 2), y ^ 4 = 1 := by decide
    exact hpow4 (by rw [← e.apply_symm_apply v, ← map_pow, hall _, map_one])
  · have hsq : n * n = 8 := by simpa [sq] using hcard.symm
    have hle2 : n ≤ 2 := by nlinarith
    have hge3 : 3 ≤ n := by nlinarith
    omega
  · have hn2 : n = 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · omega
      · have : 3 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hgt 3; norm_num at this; omega
    subst hn2
    let x : Multiplicative (ZMod 4 × ZMod 2) := Multiplicative.ofAdd (1, 0)
    have hex2 : (e x) ^ 2 = 1 := funext fun i ↦ by
      change (2 : ℕ) • (e x i).toAdd = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]
    exact (by decide : x ^ 2 ≠ 1) (e.injective (by rw [map_pow, hex2, map_one]))

end Homocyclic

/-! ### Homocyclic common-transversal theorems (`cor:homocyclic`) and errata witnesses -/

section HomocyclicCorollaries

open Subgroup

private lemma isComplement'_iff_disjoint_and_sup_eq_top_krs {G : Type*} [CommGroup G]
    {H K : Subgroup G} : H.IsComplement' K ↔ Disjoint H K ∧ H ⊔ K = ⊤ := by
  have h := mem_commonComplements_iff_disjoint_and_sup_eq_top (A := fun _ : Unit ↦ H) (H := K)
  have hc : H.IsComplement' K ↔ K ∈ commonComplements (fun _ : Unit ↦ H) := by
    simp [mem_commonComplements_iff]
  rw [hc, h]; simp only [forall_const]
  exact ⟨fun ⟨hd, hs⟩ ↦ ⟨hd.symm, sup_comm K H ▸ hs⟩,
    fun ⟨hd, hs⟩ ↦ ⟨hd.symm, sup_comm H K ▸ hs⟩⟩

private lemma exponent_fin_succ_zmod (k m : ℕ) (hm : 0 < m) :
    Monoid.exponent (Fin (k + 1) → Multiplicative (ZMod m)) = m := by
  have _ : NeZero m := ⟨hm.ne'⟩
  refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ funext fun i ↦ by
    change m • (x i).toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_self, zero_smul]) ?_
  let g : Fin (k + 1) → Multiplicative (ZMod m) := fun _ ↦ Multiplicative.ofAdd 1
  have hord : orderOf g = m := orderOf_eq_of_pow_and_pow_div_prime
    (funext fun _ ↦ by change m • (1 : ZMod m) = 0; simp) fun q hq hqm hpow ↦ by
      have h0 := congrFun hpow 0
      change ((m / q : ℕ) • (1 : ZMod m)) = 0 at h0
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h0
      have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hm hqm) hq.pos) h0
      have hlt := Nat.div_lt_self hm hq.one_lt; omega
  calc m = orderOf g := hord.symm
    _ ∣ Monoid.exponent (Fin (k + 1) → Multiplicative (ZMod m)) := Monoid.order_dvd_exponent g

private theorem exists_complement'_of_isHomocyclic_of_pow_exponent_eq_one :
    ∀ (n : ℕ) {K : Type*} [CommGroup K] [Finite K] (H : Subgroup K),
      Nat.card H = n → IsHomocyclic H → (∀ x : K, x ^ Monoid.exponent H = 1) →
      ∃ D : Subgroup K, H.IsComplement' D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K _ _ H hcard hhom hexp
  classical
  by_cases hn : n ≤ 1
  · refine ⟨⊤, isComplement'_iff_disjoint_and_sup_eq_top_krs.mpr ?_⟩
    have hbot : H = ⊥ := Subgroup.card_eq_one.mp (le_antisymm (hcard.symm ▸ hn) Nat.card_pos)
    rw [hbot]; exact ⟨disjoint_bot_left, bot_sup_eq ⊤⟩
  push Not at hn
  obtain ⟨r, m, hm_pos, ⟨e⟩⟩ := (isHomocyclic_iff_exists_fin_zmod H).mp hhom
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  have hH_card : Nat.card H = m ^ r := by rw [Nat.card_congr e.toEquiv, Nat.card_pi]; simp
  have hr_ge1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by rw [hr0, pow_zero] at hH_card; omega
  have hm_gt1 : 1 < m := by
    by_contra hm1; have hm_eq : m = 1 := by omega
    rw [hm_eq, one_pow] at hH_card; omega
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_one.mpr hr_ge1
  have hH_exp : Monoid.exponent H = m :=
    (Monoid.exponent_eq_of_mulEquiv e).trans (exponent_fin_succ_zmod r' m hm_pos)
  have hK_exp : Monoid.exponent K = m := Nat.dvd_antisymm
    (Monoid.exponent_dvd_of_forall_pow_eq_one (hH_exp ▸ hexp))
    (hH_exp ▸ Monoid.exponent_dvd_of_monoidHom H.subtype H.subtype_injective)
  let y₀ : Fin (r' + 1) → Multiplicative (ZMod m) := Pi.mulSingle 0 (Multiplicative.ofAdd 1)
  have hy₀_ord : orderOf y₀ = m := orderOf_eq_of_pow_and_pow_div_prime
    (funext fun i ↦ by
      rcases eq_or_ne i 0 with rfl | hi
      · change m • (1 : ZMod m) = 0; simp
      · change y₀ i ^ m = 1; dsimp only [y₀]; rw [Pi.mulSingle_eq_of_ne hi, one_pow])
    fun q hq hqm hpow ↦ by
      have h0 := congrFun hpow 0
      change ((m / q : ℕ) • (1 : ZMod m)) = 0 at h0
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h0
      have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hm_pos hqm) hq.pos) h0
      have hlt := Nat.div_lt_self hm_pos hq.one_lt; omega
  let C : Subgroup K := Subgroup.zpowers (e.symm y₀ : K)
  have hCH : C ≤ H := Subgroup.zpowers_le.mpr (e.symm y₀).2
  have hC_ord : Nat.card C = m := by
    rw [Nat.card_zpowers]
    change orderOf (H.subtype (e.symm y₀)) = m
    rw [orderOf_injective H.subtype H.subtype_injective (e.symm y₀), e.symm.orderOf_eq, hy₀_ord]
  have hC_add_card : Nat.card C.toAddSubgroup = AddMonoid.exponent (Additive K) := by
    have he1 : C ≃ C.toAddSubgroup := ⟨fun z ↦ ⟨Additive.ofMul z.1, z.2⟩,
      fun z ↦ ⟨Additive.toMul z.1, z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Nat.card_congr he1, hC_ord, ← hK_exp]
    exact (Monoid.exponent_eq_of_mulEquiv (MulEquiv.refl K)).trans rfl
  have hC_add_cyc : IsAddCyclic C.toAddSubgroup :=
    isAddCyclic_additive_iff.mpr (isCyclic_zpowers (e.symm y₀ : K))
  obtain ⟨M_add, hCM_add⟩ :=
    AddCommGroup.exists_isCompl_of_isAddCyclic_card_eq_exponent hC_add_cyc hC_add_card
  let M : Subgroup K := Subgroup.toAddSubgroup.symm M_add
  have hCM : IsCompl C M := Subgroup.toAddSubgroup.isCompl_iff.mpr (by simpa [M] using hCM_add)
  have hCM_compl : C.IsComplement' M :=
    isComplement'_iff_disjoint_and_sup_eq_top_krs.mpr ⟨hCM.disjoint, hCM.sup_eq_top⟩
  have hHM_compl : Disjoint C (H ⊓ M) ∧ C ⊔ (H ⊓ M) = H :=
    ⟨hCM.disjoint.mono_right inf_le_right, le_antisymm (sup_le hCH inf_le_left) fun h hh ↦ by
      obtain ⟨c, hc, m₁, hm₁, hcm⟩ := Subgroup.mem_sup.mp (hCM.sup_eq_top ▸ mem_top h)
      have hm₁H : m₁ ∈ H := (show m₁ = c⁻¹ * h by rw [← hcm]; group) ▸
        H.mul_mem (H.inv_mem (hCH hc)) hh
      exact hcm ▸ mul_mem (mem_sup_left hc) (mem_sup_right ⟨hm₁H, hm₁⟩)⟩
  let φ : H →* (Fin r' → Multiplicative (ZMod m)) :=
    ⟨⟨fun h i ↦ e h i.succ, funext fun _ ↦ by simp⟩, fun _ _ ↦ funext fun _ ↦ by simp⟩
  have hφ_surj : Function.Surjective φ := fun z ↦ ⟨e.symm (Fin.cases 1 z), funext fun i ↦ by
    change e (e.symm (Fin.cases 1 z)) i.succ = z i; rw [e.apply_symm_apply]; rfl⟩
  have hφ_ker : φ.ker = C.subgroupOf H := by
    ext ⟨h, hh⟩; simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, C, Subgroup.mem_zpowers_iff]
    constructor
    · intro hφ
      let a : ℤ := (e ⟨h, hh⟩ 0).toAdd.val
      refine ⟨a, ?_⟩
      have heq : y₀ ^ a = e ⟨h, hh⟩ := funext fun i ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · rw [show y₀ ^ a = y₀ ^ (e ⟨h, hh⟩ 0).toAdd.val from zpow_natCast _ _]
          change (e ⟨h, hh⟩ 0).toAdd.val • (1 : ZMod m) = (e ⟨h, hh⟩ 0).toAdd
          simp [nsmul_eq_mul]
        · change y₀ j.succ ^ a = e ⟨h, hh⟩ j.succ
          dsimp only [y₀]; rw [Pi.mulSingle_eq_of_ne j.succ_ne_zero, one_zpow]
          exact (congrFun hφ j).symm
      have he_eq : (⟨h, hh⟩ : H) = (e.symm y₀) ^ a :=
        e.injective (by rw [map_zpow, e.apply_symm_apply, heq])
      exact congrArg Subtype.val he_eq.symm
    · rintro ⟨a, ha⟩
      have he_eq : (⟨h, hh⟩ : H) = (e.symm y₀) ^ a := Subtype.ext (by simpa using ha.symm)
      ext j; change e ⟨h, hh⟩ j.succ = 1
      rw [he_eq, map_zpow, e.apply_symm_apply]
      change y₀ j.succ ^ a = 1; dsimp only [y₀]
      rw [Pi.mulSingle_eq_of_ne j.succ_ne_zero, one_zpow]
  have hHM_iso : Nonempty ((H ⊓ M : Subgroup K) ≃* (Fin r' → Multiplicative (ZMod m))) := by
    have hCHM_sub : (C.subgroupOf H).IsComplement' ((H ⊓ M).subgroupOf H) :=
      isComplement'_iff_disjoint_and_sup_eq_top_krs.mpr
        ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun ⟨_, _⟩ ⟨hz1, hz2⟩ ↦
          Subtype.ext (mem_bot.mp (hHM_compl.1.le_bot ⟨hz1, hz2⟩))),
        eq_top_iff.mpr fun ⟨h, hhH⟩ _ ↦ by
          obtain ⟨u, hu, v, hv, huv⟩ := Subgroup.mem_sup.mp (hHM_compl.2.symm ▸ hhH)
          rw [show (⟨h, hhH⟩ : H) = ⟨u, hCH hu⟩ * ⟨v, hv.1⟩ from Subtype.ext huv.symm]
          exact mul_mem (mem_sup_left hu) (mem_sup_right hv)⟩
    let ψ : H ⧸ C.subgroupOf H →* (Fin r' → Multiplicative (ZMod m)) :=
      QuotientGroup.lift (C.subgroupOf H) φ fun _ hx ↦ hφ_ker ▸ hx
    let eψ : H ⧸ C.subgroupOf H ≃* (Fin r' → Multiplicative (ZMod m)) := MulEquiv.ofBijective ψ
      ⟨(MonoidHom.ker_eq_bot_iff ψ).mp (eq_bot_iff.mpr fun q hq ↦ by
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
        rw [mem_bot, QuotientGroup.eq_one_iff]; exact hφ_ker ▸ hq),
       fun z ↦ let ⟨h, hh⟩ := hφ_surj z; ⟨QuotientGroup.mk h, hh⟩⟩
    exact ⟨(Subgroup.subgroupOfEquivOfLe inf_le_left).symm.trans
      (hCHM_sub.symm.QuotientMulEquiv.symm.trans eψ)⟩
  obtain ⟨eHM⟩ := hHM_iso
  rcases eq_or_ne r' 0 with rfl | hr'_ne
  · have hHM_bot : H ⊓ M = ⊥ := Subgroup.card_eq_one.mp <| by
      rw [Nat.card_congr eHM.toEquiv, Nat.card_pi]; simp
    exact ⟨M, (show H = C by rw [← hHM_compl.2, hHM_bot, sup_bot_eq]) ▸ hCM_compl⟩
  · obtain ⟨r'', rfl⟩ := Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero hr'_ne)
    have hHM_M_iso : (H ⊓ M).subgroupOf M ≃* (Fin (r'' + 1) → Multiplicative (ZMod m)) :=
      (Subgroup.subgroupOfEquivOfLe inf_le_right).trans eHM
    have hHM_card_lt : Nat.card ((H ⊓ M).subgroupOf M) < n := by
      rw [Nat.card_congr hHM_M_iso.toEquiv, Nat.card_pi, ← hcard, hH_card]
      simp only [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      exact Nat.pow_lt_pow_right hm_gt1 (Nat.lt_succ_self (r'' + 1))
    have hHM_exp : Monoid.exponent ((H ⊓ M).subgroupOf M) = m :=
      (Monoid.exponent_eq_of_mulEquiv hHM_M_iso).trans (exponent_fin_succ_zmod r'' m hm_pos)
    obtain ⟨D₀, hD₀⟩ := ih (Nat.card ((H ⊓ M).subgroupOf M)) hHM_card_lt ((H ⊓ M).subgroupOf M) rfl
      ((isHomocyclic_iff_exists_fin_zmod _).mpr ⟨r'' + 1, m, hm_pos, ⟨hHM_M_iso⟩⟩)
      (fun z ↦ by rw [hHM_exp]; exact Subtype.ext (by simpa [← hH_exp] using hexp z.1))
    rw [isComplement'_iff_disjoint_and_sup_eq_top_krs] at hD₀
    refine ⟨D₀.map M.subtype, isComplement'_iff_disjoint_and_sup_eq_top_krs.mpr
      ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxH, d, hdD₀, hdx⟩ ↦
        mem_bot.mpr (hdx.symm.trans (congrArg Subtype.val
          (mem_bot.mp (hD₀.1.le_bot ⟨⟨hdx ▸ hxH, d.2⟩, hdD₀⟩))))), ?_⟩⟩
    have hHMD : (H ⊓ M) ⊔ D₀.map M.subtype = M := le_antisymm
      (sup_le inf_le_right (Subgroup.map_subtype_le D₀)) fun z hzM ↦ by
        obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup.mp (hD₀.2 ▸ mem_top (⟨z, hzM⟩ : M))
        rw [show z = (a : K) * (b : K) from (congrArg Subtype.val hab).symm]
        exact mul_mem (mem_sup_left ha) (mem_sup_right ⟨b, hb, rfl⟩)
    rw [← hHM_compl.2, sup_assoc, hHMD, hCM.sup_eq_top]

/-- Repaired sharp version of `\label{cor:homocyclic}` (common-complement form): pairwise
isomorphic homocyclic subgroups $A_1, \dots, A_t$ of a finite abelian group $G$ admit a common
complement in $K = \bigsqcup_i A_i$ whenever every prime divisor of $|A_1|$ is at least $t$. -/
theorem commonComplements_sup_nonempty_of_isHomocyclic_pairwise_iso {G : Type*} [CommGroup G]
    [Finite G] {ι : Type*} [Finite ι] (A : ι → Subgroup G) (hhom : ∀ i, IsHomocyclic (A i))
    (hiso : ∀ i j, Nonempty (A i ≃* A j))
    (hprime : ∀ i (p : ℕ), p.Prime → p ∣ Nat.card (A i) → Nat.card ι ≤ p) :
    (commonComplements (fun i ↦ (A i).subgroupOf (⨆ j, A j))).Nonempty := by
  classical
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨⊤, mem_commonComplements_iff.mpr fun i ↦ isEmptyElim i⟩
  let K : Subgroup G := ⨆ j, A j; let m := Monoid.exponent (A i₀)
  have hkill_K : ∀ x : K, x ^ m = 1 := fun ⟨x, hx⟩ ↦ by
    let S : Subgroup G := {
      carrier := {g : G | g ^ m = 1}, one_mem' := one_pow m
      mul_mem' := fun ha hb ↦ (by change (_ * _) ^ m = 1; rw [mul_pow, ha, hb, one_mul])
      inv_mem' := fun ha ↦ (by change _⁻¹ ^ m = 1; rw [inv_pow, ha, inv_one]) }
    have hK_le : K ≤ S := iSup_le fun j a ha ↦ by
      obtain ⟨e⟩ := hiso j i₀
      have hpow : (⟨a, ha⟩ : A j) ^ m = 1 :=
        e.injective (by rw [map_pow, map_one]; exact Monoid.pow_exponent_eq_one (e ⟨a, ha⟩))
      exact congrArg Subtype.val hpow
    exact Subtype.ext (hK_le hx)
  exact commonComplements_nonempty_of_isComplemented_iso (fun i ↦ (A i).subgroupOf K)
    (fun i ↦ let ei := Subgroup.subgroupOfEquivOfLe (le_iSup A i)
      exists_complement'_of_isHomocyclic_of_pow_exponent_eq_one (Nat.card ((A i).subgroupOf K))
        ((A i).subgroupOf K) rfl ((isHomocyclic_congr ei).mpr (hhom i))
        ((Monoid.exponent_eq_of_mulEquiv (ei.trans (hiso i i₀).some)).symm ▸ hkill_K))
    (fun i j ↦ ⟨(Subgroup.subgroupOfEquivOfLe (le_iSup A i)).trans
      ((hiso i j).some.trans (Subgroup.subgroupOfEquivOfLe (le_iSup A j)).symm)⟩)
    (fun i p hp hdvd ↦ hprime i p hp <| by
      rwa [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_iSup A i)).toEquiv])

/-- Repaired sharp version of `\label{cor:homocyclic}` (common-transversal form): pairwise
isomorphic homocyclic subgroups $A_1, \dots, A_t$ of a finite abelian group $G$ admit a common
transversal in $G$ whenever every prime divisor of $|A_1|$ is at least $t$. -/
theorem commonTransversals_nonempty_of_isHomocyclic_pairwise_iso {G : Type*} [CommGroup G]
    [Finite G] {ι : Type*} [Finite ι] (A : ι → Subgroup G) (hhom : ∀ i, IsHomocyclic (A i))
    (hiso : ∀ i j, Nonempty (A i ≃* A j))
    (hprime : ∀ i (p : ℕ), p.Prime → p ∣ Nat.card (A i) → Nat.card ι ≤ p) :
    (commonTransversals A).Nonempty := by
  obtain ⟨H, hH⟩ := commonComplements_sup_nonempty_of_isHomocyclic_pairwise_iso A hhom hiso hprime
  exact (commonTransversals_nonempty_iff_iSup A).mpr
    ⟨(H : Set ↥(⨆ j, A j)), mem_commonTransversals_of_mem_commonComplements hH⟩

/-- Odd-order $t = 3$ specialization of `commonTransversals_nonempty_of_isHomocyclic_pairwise_iso`:
any three pairwise isomorphic homocyclic subgroups of odd order in a finite abelian group share a
common transversal. -/
theorem commonTransversals_nonempty_finThree_of_isHomocyclic_pairwise_iso {G : Type*} [CommGroup G]
    [Finite G] (A : Fin 3 → Subgroup G) (hhom : ∀ i, IsHomocyclic (A i))
    (hiso : ∀ i j, Nonempty (A i ≃* A j)) (hodd : Odd (Nat.card (A 0))) :
    (commonTransversals A).Nonempty :=
  commonTransversals_nonempty_of_isHomocyclic_pairwise_iso A hhom hiso fun i p hp hdvd ↦ by
    have hp_odd : Odd p := hodd.of_dvd_nat ((Nat.card_congr (hiso i 0).some.toEquiv) ▸ hdvd)
    have hp_ne2 : p ≠ 2 := fun h2 ↦ absurd (h2 ▸ hp_odd) (by decide)
    have := hp.two_le; rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega

/-- Unconditional $t \le 2$ common-transversal theorem: any family of at most two subgroups of equal
order in a finite group admits a common transversal. -/
theorem commonTransversals_nonempty_of_card_le_two {G : Type*} [Group G] [Finite G]
    {ι : Type*} [Finite ι] (A : ι → Subgroup G) (hcard : Nat.card ι ≤ 2)
    (hord : ∀ i j, Nat.card (A i) = Nat.card (A j)) : (commonTransversals A).Nonempty := by
  classical
  let _ := Fintype.ofFinite ι; rw [Nat.card_eq_fintype_card] at hcard
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    exact ⟨Set.univ, mem_commonTransversals_iff.mpr fun i ↦ isEmptyElim i⟩
  · rcases (by omega : Fintype.card ι = 1 ∨ Fintype.card ι = 2) with h1 | h2
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (h1 ▸ Nat.one_pos)
      have huniq : ∀ i : ι, i = i₀ := fun i ↦ by
        obtain ⟨_, ha⟩ := Fintype.card_eq_one_iff.mp h1; exact (ha i).trans (ha i₀).symm
      refine ⟨Set.range (Quotient.out : G ⧸ A i₀ → G), mem_commonTransversals_iff.mpr fun i ↦ ?_⟩
      rw [huniq i, isComplement_iff_existsUnique_inv_mul_mem]; intro g
      let q₀ : G ⧸ A i₀ := QuotientGroup.mk g
      exact ⟨⟨Quotient.out q₀, q₀, rfl⟩, QuotientGroup.eq.mp (Quotient.out_eq q₀),
        fun ⟨_, q, rfl⟩ hmem ↦ Subtype.ext (congrArg Quotient.out
          ((Quotient.out_eq q).symm.trans (QuotientGroup.eq.mpr hmem)))⟩
    · let e : ι ≃ Fin 2 := Fintype.equivFinOfCardEq h2
      have hidx : (A (e.symm 0)).index = (A (e.symm 1)).index := Nat.mul_left_cancel Nat.card_pos
        ((hord (e.symm 0) (e.symm 1) ▸ (A (e.symm 0)).card_mul_index).trans
          (A (e.symm 1)).card_mul_index.symm)
      obtain ⟨T, hT, _⟩ := exists_mem_commonTransversals_pair_of_index_eq hidx
      refine ⟨T, mem_commonTransversals_iff.mpr fun i ↦ ?_⟩
      rw [← e.symm_apply_apply i]; have hT' := mem_commonTransversals_iff.mp hT
      generalize e i = k; fin_cases k <;> [exact hT' 0; exact hT' 1]

/-- Unconditional squarefree-order case of `\label{cor:homocyclic}`: homocyclic subgroups of equal
squarefree order are necessarily cyclic and hence pairwise isomorphic. -/
theorem commonTransversals_nonempty_of_isHomocyclic_squarefree {G : Type*} [CommGroup G] [Finite G]
    {ι : Type*} [Finite ι] (A : ι → Subgroup G) (hhom : ∀ i, IsHomocyclic (A i))
    (hcard : ∀ i j, Nat.card (A i) = Nat.card (A j)) (hsq : ∀ i, Squarefree (Nat.card (A i)))
    (hprime : ∀ i (p : ℕ), p.Prime → p ∣ Nat.card (A i) → Nat.card ι ≤ p) :
    (commonTransversals A).Nonempty := by
  have hcyc : ∀ i, IsCyclic (A i) := fun i ↦ by
    obtain ⟨r, n, hn, ⟨e⟩⟩ := (isHomocyclic_iff_exists_fin_zmod (A i)).mp (hhom i)
    have _ : NeZero n := ⟨hn.ne'⟩
    have hcard_i : Nat.card (A i) = n ^ r := by rw [Nat.card_congr e.toEquiv, Nat.card_pi]; simp
    by_cases hr1 : r ≤ 1
    · interval_cases r
      · have _ : Subsingleton (A i) :=
          Finite.card_le_one_iff_subsingleton.mp (by simpa using hcard_i.le)
        exact isCyclic_of_subsingleton
      · let e1 := (MulEquiv.funUnique (Fin 1) (Multiplicative (ZMod n))).symm.trans e.symm
        exact isCyclic_of_surjective e1 e1.surjective
    · by_cases hn1 : n ≤ 1
      · have hn_eq : n = 1 := by omega
        have _ : Subsingleton (A i) :=
          Finite.card_le_one_iff_subsingleton.mp (by rw [hcard_i, hn_eq, one_pow])
        exact isCyclic_of_subsingleton
      · let p := n.minFac; have hp : p.Prime := Nat.minFac_prime (by omega)
        have hp2_dvd : p * p ∣ Nat.card (A i) := by
          rw [hcard_i]; exact (by rw [sq]; exact mul_dvd_mul (Nat.minFac_dvd n) (Nat.minFac_dvd n) :
            p * p ∣ n ^ 2).trans (Nat.pow_dvd_pow n (by omega))
        exact False.elim (hp.prime.not_isUnit ((hsq i) p hp2_dvd))
  have hiso : ∀ i j, Nonempty (A i ≃* A j) := fun i j ↦ by
    let _ : IsCyclic (A i) := hcyc i; let _ : IsCyclic (A j) := hcyc j
    have _ : NeZero (Nat.card (A i)) := ⟨Nat.card_pos.ne'⟩
    have _ : NeZero (Nat.card (A j)) := ⟨Nat.card_pos.ne'⟩
    exact ⟨(zmodCyclicMulEquiv (hcyc i)).symm.trans
      ((AddEquiv.toMultiplicative (ZMod.ringEquivCongr (hcard i j)).toAddEquiv).trans
        (zmodCyclicMulEquiv (hcyc j)))⟩
  exact commonTransversals_nonempty_of_isHomocyclic_pairwise_iso A hhom hiso hprime

private def embNineThree :
    Multiplicative (ZMod 9 × ZMod 3) →* Multiplicative (ZMod 9 × ZMod 3 × ZMod 3) where
  toFun g := Multiplicative.ofAdd (g.toAdd.1, g.toAdd.2, 0)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem orderOf_eq_nine_of_pow_nine {G : Type*} [Group G] {x : G}
    (h9 : x ^ 9 = 1) (h3 : x ^ 3 ≠ 1) : orderOf x = 9 :=
  orderOf_eq_of_pow_and_pow_div_prime h9 fun q hq hqd ↦ by
    have hqd' : q ∣ 3 ^ 2 := (show (9 : ℕ) = 3 ^ 2 by norm_num) ▸ hqd
    have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp
      (hq.dvd_of_dvd_pow hqd')
    subst hq3; simpa using h3

private noncomputable def zpowersMulEquivFinOneZMod9 {G : Type*} [CommGroup G] {x : G}
    (h9 : Nat.card (Subgroup.zpowers x) = 9) :
    Subgroup.zpowers x ≃* (Fin 1 → Multiplicative (ZMod 9)) :=
  (zmodCyclicMulEquiv (isCyclic_zpowers x)).symm.trans
    ((AddEquiv.toMultiplicative (ZMod.ringEquivCongr h9).toAddEquiv).trans
      (MulEquiv.funUnique (Fin 1) _).symm)

private theorem cor_homocyclic_aux_A₀_equiv :
    let G := Multiplicative (ZMod 9 × ZMod 3)
    let A₀ : Subgroup G := Subgroup.closure
      {Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3)),
       Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3))}
    (∀ g, g ∈ A₀ ↔ g ^ 3 = 1) ∧ Nonempty (A₀ ≃* (Fin 2 → Multiplicative (ZMod 3))) := by
  intro G A₀
  have hA₀_iff : ∀ g, g ∈ A₀ ↔ g ^ 3 = 1 := fun g ↦ by
    let S : Subgroup G := {
      carrier := {g : G | g ^ 3 = 1}, one_mem' := one_pow 3
      mul_mem' := fun ha hb ↦ by change (_ * _) ^ 3 = 1; rw [mul_pow, ha, hb, one_mul]
      inv_mem' := fun ha ↦ by change _⁻¹ ^ 3 = 1; rw [inv_pow, ha, inv_one]
    }
    have hAS : A₀ = S := le_antisymm
      (by rw [Subgroup.closure_le]; rintro x (rfl | rfl) <;>
            exact show _ ^ 3 = 1 by decide)
      fun g hg ↦ by
        change g ^ 3 = 1 at hg; rcases hg_eq : g.toAdd with ⟨x, y⟩
        have hx3 : (3 : ℕ) • x = 0 := by
          have h1 := congrArg (fun z : G ↦ z.toAdd.1) hg; rwa [toAdd_pow, hg_eq, Prod.smul_mk] at h1
        have hx_mem : ∀ u : ZMod 9, (3 : ℕ) • u = 0 → ∃ c : Fin 3, u = (c.val : ℕ) • (3 : ZMod 9) :=
          by decide
        obtain ⟨c, hc⟩ := hx_mem x hx3
        have hg_eq' : g = (Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3))) ^ c.val *
            (Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3))) ^ y.val := by
          apply Multiplicative.toAdd.injective
          change g.toAdd =
            c.val • ((3 : ZMod 9), (0 : ZMod 3)) + y.val • ((0 : ZMod 9), (1 : ZMod 3))
          rw [hg_eq, hc]; simp [Prod.smul_mk]
        rw [hg_eq']
        exact A₀.mul_mem (A₀.pow_mem (Subgroup.subset_closure (by simp)) _)
          (A₀.pow_mem (Subgroup.subset_closure (by simp)) _)
    exact SetLike.ext_iff.mp hAS g
  have hmul3 : ∀ a b : ZMod 3, (((a + b).val : ZMod 9) * 3) =
      ((a.val : ZMod 9) * 3) + ((b.val : ZMod 9) * 3) := by decide
  let φ : (Fin 2 → Multiplicative (ZMod 3)) →* A₀ := {
    toFun := fun f ↦ ⟨Multiplicative.ofAdd (((f 0).toAdd.val : ZMod 9) * 3, (f 1).toAdd),
      (hA₀_iff _).mpr <| by
        have h3 : ∀ a : ZMod 3, (3 : ℕ) • ((a.val : ZMod 9) * 3) = 0 := by decide
        apply Multiplicative.toAdd.injective; rw [toAdd_pow, Prod.smul_mk]; ext
        · exact h3 (f 0).toAdd
        · change (3 : ℕ) • (f 1).toAdd = 0
          rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]⟩
    map_one' := Subtype.ext (by simp; rfl)
    map_mul' := fun f g ↦ Subtype.ext <| Multiplicative.toAdd.injective <|
      Prod.ext (hmul3 (f 0).toAdd (g 0).toAdd) rfl
  }
  have hφ_bij : Function.Bijective φ :=
    ⟨(MonoidHom.ker_eq_bot_iff φ).mp (eq_bot_iff.mpr fun f hf ↦ by
      have hker0 : ∀ a : ZMod 3, (a.val : ZMod 9) * 3 = 0 → a = 0 := by decide
      exact mem_bot.mpr (funext fun i ↦ by
        fin_cases i
        · exact Multiplicative.toAdd.injective (hker0 _ (congrArg (fun z : A₀ ↦ z.1.toAdd.1) hf))
        · exact Multiplicative.toAdd.injective (congrArg (fun z : A₀ ↦ z.1.toAdd.2) hf))),
     fun ⟨g, hg⟩ ↦ by
      have hsurj3 : ∀ x : ZMod 9, (3 : ℕ) • x = 0 → ∃ a : ZMod 3, (a.val : ZMod 9) * 3 = x := by
        decide
      obtain ⟨a, ha⟩ := hsurj3 g.toAdd.1 (congrArg (fun z : G ↦ z.toAdd.1) ((hA₀_iff g).mp hg))
      exact ⟨fun i ↦ if i = 0 then Multiplicative.ofAdd a else Multiplicative.ofAdd g.toAdd.2,
        Subtype.ext (Multiplicative.toAdd.injective (Prod.ext ha rfl))⟩⟩
  exact ⟨hA₀_iff, ⟨(MulEquiv.ofBijective φ hφ_bij).symm⟩⟩

private theorem card_nine_prime_ge_three {A : Type*} (h9 : Nat.card A = 9) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ Nat.card A) : 3 ≤ p := by
  have hp3 : p ∣ 3 ^ 2 := by simpa [h9] using hdvd
  have hpeq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
    (hp.dvd_of_dvd_pow hp3)
  omega

/-- Errata counterexample ($t = 2$) to the intermediate claims of `\label{cor:homocyclic}`
(`L392–L408`) in $\mathbb{Z}/9\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$. -/
theorem cor_homocyclic_proof_counterexample_t_two :
    ∃ A : Fin 2 → Subgroup (Multiplicative (ZMod 9 × ZMod 3)),
      (∀ i, IsHomocyclic (A i)) ∧ (∀ i j, Nat.card (A i) = Nat.card (A j)) ∧
      (∀ i (p : ℕ), p.Prime → p ∣ Nat.card (A i) → Nat.card (Fin 2) ≤ p) ∧
      (⨆ i, A i) = ⊤ ∧ Monoid.exponent ↥(⨆ i, A i) ≠ Monoid.exponent (A 0) ∧
      ¬ (∃ B : Subgroup ↥(⨆ i, A i), ((A 0).subgroupOf (⨆ i, A i)).IsComplement' B) ∧
      commonComplements (fun i ↦ (A i).subgroupOf (⨆ i, A i)) = ∅ := by
  let G := Multiplicative (ZMod 9 × ZMod 3)
  let A₀ : Subgroup G := Subgroup.closure
    {Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3)),
     Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3))}
  let A₁ : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3)))
  let A : Fin 2 → Subgroup G := ![A₀, A₁]
  obtain ⟨hA₀_iff, ⟨eA₀⟩⟩ := cor_homocyclic_aux_A₀_equiv
  have hA₁_card : Nat.card A₁ = 9 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_nine_of_pow_nine (by decide) (by decide)
  have hA₀_card : Nat.card A₀ = 9 := by rw [Nat.card_congr eA₀.toEquiv, Nat.card_pi]; simp
  have hK_top : (⨆ i, A i) = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    rcases hg_eq : g.toAdd with ⟨x, y⟩
    have hx : Multiplicative.ofAdd (x, (0 : ZMod 3)) ∈ A 1 := Subgroup.mem_zpowers_iff.mpr
      ⟨(x.val : ℤ), (by change Multiplicative.ofAdd (x.val • ((1 : ZMod 9), (0 : ZMod 3))) = _
                        simp [Prod.smul_mk])⟩
    have hy : Multiplicative.ofAdd ((0 : ZMod 9), y) ∈ A 0 := by
      change Multiplicative.ofAdd ((0 : ZMod 9), y) ∈ A₀
      rw [show Multiplicative.ofAdd ((0 : ZMod 9), y) =
          (Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3))) ^ y.val by
        change _ = Multiplicative.ofAdd (y.val • ((0 : ZMod 9), (1 : ZMod 3))); simp [Prod.smul_mk]]
      exact A₀.pow_mem (Subgroup.subset_closure (by simp)) y.val
    rw [show g = Multiplicative.ofAdd (x, (0 : ZMod 3)) * Multiplicative.ofAdd ((0 : ZMod 9), y)
      from Multiplicative.toAdd.injective (by rw [toAdd_mul, hg_eq]; simp)]
    exact (⨆ i, A i).mul_mem (le_iSup A 1 hx) (le_iSup A 0 hy)
  have hexp_A₀ : Monoid.exponent (A 0) = 3 := Nat.dvd_antisymm
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext ((hA₀_iff x.1).mp x.2))
    (by
      let y : A 0 := ⟨Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3)),
        Subgroup.subset_closure (by simp)⟩
      have hy3 : orderOf y = 3 := orderOf_eq_prime (by decide) (by decide)
      calc 3 = orderOf y := hy3.symm
        _ ∣ Monoid.exponent (A 0) := Monoid.order_dvd_exponent y)
  have hexp_K : Monoid.exponent ↥(⨆ i, A i) ≠ Monoid.exponent (A 0) := fun h ↦ by
    have h1 : (⟨Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3)), hK_top ▸ mem_top _⟩ :
        ↥(⨆ i, A i)) ^ Monoid.exponent ↥(⨆ i, A i) = 1 := Monoid.pow_exponent_eq_one _
    rw [h.trans hexp_A₀] at h1
    exact (by decide : (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3))) ^ 3 ≠ 1)
      (congrArg Subtype.val h1)
  have hno_compl : ¬ ∃ B : Subgroup ↥(⨆ i, A i), ((A 0).subgroupOf (⨆ i, A i)).IsComplement' B := by
    rintro ⟨B, hB⟩
    have hB_card : Nat.card B = 3 := by
      have hmul := hB.card_mul_card
      have hsub : Nat.card ((A 0).subgroupOf (⨆ i, A i)) = 9 := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_iSup A 0)).toEquiv]; exact hA₀_card
      have hK : Nat.card ↥(⨆ i, A i) = 27 := by
        rw [hK_top, Subgroup.card_top]; change Nat.card (ZMod 9 × ZMod 3) = 27; simp
      rw [hsub, hK] at hmul; omega
    have _ : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨b, hb1⟩ := exists_ne (1 : B)
    let _ := Fintype.ofFinite B
    have hpow : b ^ Fintype.card B = 1 := pow_card_eq_one
    rw [← Nat.card_eq_fintype_card, hB_card] at hpow
    exact hb1 (Subtype.ext (mem_bot.mp (hB.disjoint.le_bot
      ⟨(hA₀_iff b.1.1).mpr (congrArg (fun z : B ↦ z.1.1) hpow), b.2⟩)))
  refine ⟨A, fun i ↦ ?_, fun i j ↦ ?_, fun i p hp hdvd ↦ ?_, hK_top, hexp_K, hno_compl, ?_⟩
  · fin_cases i
    · exact (isHomocyclic_iff_exists_fin_zmod _).mpr ⟨2, 3, by decide, ⟨eA₀⟩⟩
    · exact (isHomocyclic_iff_exists_fin_zmod _).mpr
        ⟨1, 9, by decide, ⟨zpowersMulEquivFinOneZMod9 hA₁_card⟩⟩
  · have h9 : ∀ k : Fin 2, Nat.card (A k) = 9 := fun k ↦ by
      fin_cases k <;> [exact hA₀_card; exact hA₁_card]
    rw [h9 i, h9 j]
  · have h9 : Nat.card (A i) = 9 := by fin_cases i <;> [exact hA₀_card; exact hA₁_card]
    have := card_nine_prime_ge_three h9 hp hdvd
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  · exact Set.eq_empty_iff_forall_notMem.mpr fun B hB ↦
      hno_compl ⟨B, mem_commonComplements_iff.mp hB 0⟩

/-- Errata counterexample ($t = 3$, $p = 3 \ge 3$) to the intermediate claims of
`\label{cor:homocyclic}` (`L392–L408`) in
$\mathbb{Z}/9\mathbb{Z} \times (\mathbb{Z}/3\mathbb{Z})^2$. -/
theorem cor_homocyclic_proof_counterexample_t_three :
    ∃ A : Fin 3 → Subgroup (Multiplicative (ZMod 9 × ZMod 3 × ZMod 3)),
      (∀ i, IsHomocyclic (A i)) ∧
      (∀ i j, Nat.card (A i) = Nat.card (A j)) ∧
      (∀ i (p : ℕ), p.Prime → p ∣ Nat.card (A i) → Nat.card (Fin 3) ≤ p) ∧
      (⨆ i, A i) = ⊤ ∧
      Monoid.exponent ↥(⨆ i, A i) ≠ Monoid.exponent (A 0) ∧
      ¬ (∃ B : Subgroup ↥(⨆ i, A i), ((A 0).subgroupOf (⨆ i, A i)).IsComplement' B) ∧
      commonComplements (fun i ↦ (A i).subgroupOf (⨆ i, A i)) = ∅ := by
  let G := Multiplicative (ZMod 9 × ZMod 3 × ZMod 3)
  let A₀_two : Subgroup (Multiplicative (ZMod 9 × ZMod 3)) := Subgroup.closure
    {Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3)),
     Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3))}
  let A₀ : Subgroup G := A₀_two.map embNineThree
  let A₁ : Subgroup G :=
    Subgroup.zpowers (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3), (0 : ZMod 3)))
  let A₂ : Subgroup G :=
    Subgroup.zpowers (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3), (1 : ZMod 3)))
  let A : Fin 3 → Subgroup G := ![A₀, A₁, A₂]
  obtain ⟨hA₀two_iff, ⟨eA₀_two⟩⟩ := cor_homocyclic_aux_A₀_equiv
  have hemb_inj : Function.Injective embNineThree := fun a b h ↦ by
    have h1 := congrArg (fun z : G ↦ (z.toAdd.1, z.toAdd.2.1)) h
    exact Multiplicative.toAdd.injective (Prod.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1))
  let eA₀ : A₀ ≃* (Fin 2 → Multiplicative (ZMod 3)) :=
    (Subgroup.equivMapOfInjective A₀_two embNineThree hemb_inj).symm.trans eA₀_two
  have hA₁_card : Nat.card A₁ = 9 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_nine_of_pow_nine (by decide) (by decide)
  have hA₂_card : Nat.card A₂ = 9 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_nine_of_pow_nine (by decide) (by decide)
  have hA₀_card : Nat.card A₀ = 9 := by rw [Nat.card_congr eA₀.toEquiv, Nat.card_pi]; simp
  have hK_top : (⨆ i, A i) = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    rcases hg_eq : g.toAdd with ⟨x, y, z⟩
    have h100 : Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3), (0 : ZMod 3)) ∈ ⨆ i, A i :=
      le_iSup A 1 (Subgroup.mem_zpowers _)
    have h010 : Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3), (0 : ZMod 3)) ∈ ⨆ i, A i :=
      le_iSup A 0 ⟨Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3)),
        Subgroup.subset_closure (by simp), rfl⟩
    have h001 : Multiplicative.ofAdd ((0 : ZMod 9), (0 : ZMod 3), (1 : ZMod 3)) ∈ ⨆ i, A i := by
      rw [show Multiplicative.ofAdd ((0 : ZMod 9), (0 : ZMod 3), (1 : ZMod 3)) =
          Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3), (1 : ZMod 3)) *
            (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3), (0 : ZMod 3)))⁻¹ by decide]
      exact (⨆ i, A i).mul_mem (le_iSup A 2 (Subgroup.mem_zpowers _)) ((⨆ i, A i).inv_mem h100)
    have hsum : g = (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3), (0 : ZMod 3))) ^ x.val *
        ((Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3), (0 : ZMod 3))) ^ y.val *
          (Multiplicative.ofAdd ((0 : ZMod 9), (0 : ZMod 3), (1 : ZMod 3))) ^ z.val) := by
      apply Multiplicative.toAdd.injective
      change g.toAdd = x.val • ((1 : ZMod 9), (0 : ZMod 3), (0 : ZMod 3)) +
        (y.val • ((0 : ZMod 9), (1 : ZMod 3), (0 : ZMod 3)) +
          z.val • ((0 : ZMod 9), (0 : ZMod 3), (1 : ZMod 3)))
      rw [hg_eq]; simp [Prod.smul_mk, nsmul_eq_mul]
    rw [hsum]; exact (⨆ i, A i).mul_mem (pow_mem h100 _)
      ((⨆ i, A i).mul_mem (pow_mem h010 _) (pow_mem h001 _))
  have hexp_A₀ : Monoid.exponent (A 0) = 3 := Nat.dvd_antisymm
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext <| by
      obtain ⟨w, hw, hwx⟩ := x.2; change (x : G) ^ 3 = 1
      rw [← hwx, ← map_pow, (hA₀two_iff w).mp hw, map_one])
    (by
      let y : A 0 := ⟨Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3), (0 : ZMod 3)),
        ⟨Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3)), Subgroup.subset_closure (by simp), rfl⟩⟩
      have hy3 : orderOf y = 3 := orderOf_eq_prime (by decide) (by decide)
      calc 3 = orderOf y := hy3.symm
        _ ∣ Monoid.exponent (A 0) := Monoid.order_dvd_exponent y)
  have hexp_K : Monoid.exponent ↥(⨆ i, A i) ≠ Monoid.exponent (A 0) := fun h ↦ by
    have h1 : (⟨Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3), (0 : ZMod 3)),
        hK_top ▸ mem_top _⟩ : ↥(⨆ i, A i)) ^ Monoid.exponent ↥(⨆ i, A i) = 1 :=
      Monoid.pow_exponent_eq_one _
    rw [h.trans hexp_A₀] at h1
    exact (by decide : (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3), (0 : ZMod 3))) ^ 3 ≠ 1)
      (congrArg Subtype.val h1)
  have hno_compl : ¬ ∃ B : Subgroup ↥(⨆ i, A i), ((A 0).subgroupOf (⨆ i, A i)).IsComplement' B := by
    rintro ⟨B, hB⟩
    have hB_card : Nat.card B = 9 := by
      have hmul := hB.card_mul_card
      have hsub : Nat.card ((A 0).subgroupOf (⨆ i, A i)) = 9 := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_iSup A 0)).toEquiv]; exact hA₀_card
      have hK : Nat.card ↥(⨆ i, A i) = 81 := by
        rw [hK_top, Subgroup.card_top]; change Nat.card (ZMod 9 × ZMod 3 × ZMod 3) = 81; simp
      rw [hsub, hK] at hmul; omega
    have hB_pow3 : ∀ b ∈ B, (b : ↥(⨆ i, A i)) ^ 3 = 1 := fun b hb ↦ by
      have hq3 : (QuotientGroup.mk (s := (A 0).subgroupOf (⨆ i, A i)) b) ^ 3 = 1 := by
        change QuotientGroup.mk (b ^ 3) = 1; rw [QuotientGroup.eq_one_iff]; change b.1 ^ 3 ∈ A₀
        rcases hb_eq : b.1.toAdd with ⟨x, y, z⟩
        refine ⟨Multiplicative.ofAdd ((3 : ℕ) • x, (0 : ZMod 3)), ?_, ?_⟩
        · change Multiplicative.ofAdd ((3 : ℕ) • x, (0 : ZMod 3)) ∈ A₀_two; rw [hA₀two_iff]
          have h9 : ∀ u : ZMod 9, (3 : ℕ) • ((3 : ℕ) • u) = 0 := by decide
          change Multiplicative.ofAdd ((3 : ℕ) • ((3 : ℕ) • x), (0 : ZMod 3)) = 1
          ext <;> [exact h9 x; simp]
        · apply Multiplicative.toAdd.injective
          change ((3 : ℕ) • x, (0 : ZMod 3), (0 : ZMod 3)) = (3 : ℕ) • b.1.toAdd
          rw [hb_eq, Prod.smul_mk]; ext
          · rfl
          · change (0 : ZMod 3) = (3 : ℕ) • y
            rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
          · change (0 : ZMod 3) = (3 : ℕ) • z
            rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
      have hq_inj : Function.Injective
          (QuotientGroup.mk' ((A 0).subgroupOf (⨆ i, A i)) |>.comp B.subtype) :=
        (MonoidHom.ker_eq_bot_iff _).mp (eq_bot_iff.mpr fun ⟨x, hxB⟩ hxker ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply, QuotientGroup.mk'_apply,
            coe_subtype, QuotientGroup.eq_one_iff] at hxker
          exact Subtype.ext (mem_bot.mp (hB.disjoint.le_bot ⟨hxker, hxB⟩)))
      exact congrArg (fun u : B ↦ u.1) (hq_inj (a₁ := ⟨b ^ 3, B.pow_mem hb 3⟩) (a₂ := 1)
        (by change QuotientGroup.mk (b ^ 3) = QuotientGroup.mk (1 : ↥(⨆ i, A i))
            rw [QuotientGroup.mk_one]; exact hq3))
    let proj3 : B →* Multiplicative (ZMod 3) :=
      ⟨⟨fun b ↦ Multiplicative.ofAdd b.1.1.toAdd.2.2, rfl⟩, fun _ _ ↦ rfl⟩
    have hproj3_inj : Function.Injective proj3 := (MonoidHom.ker_eq_bot_iff proj3).mp
      (eq_bot_iff.mpr fun b hbker ↦ by
        have hb3 : b.1.1 ^ 3 = 1 := congrArg (fun u : ↥(⨆ i, A i) ↦ u.1) (hB_pow3 b.1 b.2)
        have hb_z0 : b.1.1.toAdd.2.2 = 0 := congrArg Multiplicative.toAdd (hbker : proj3 b = 1)
        have hbA₀ : b.1 ∈ (A 0).subgroupOf (⨆ i, A i) := by
          change b.1.1 ∈ A₀
          refine ⟨Multiplicative.ofAdd (b.1.1.toAdd.1, b.1.1.toAdd.2.1), ?_, ?_⟩
          · change Multiplicative.ofAdd (b.1.1.toAdd.1, b.1.1.toAdd.2.1) ∈ A₀_two; rw [hA₀two_iff]
            change Multiplicative.ofAdd ((3 : ℕ) • b.1.1.toAdd.1, (3 : ℕ) • b.1.1.toAdd.2.1) = 1
            ext
            · exact congrArg (fun z : G ↦ z.toAdd.1) hb3
            · change (3 : ℕ) • b.1.1.toAdd.2.1 = 0
              rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
          · change Multiplicative.ofAdd (b.1.1.toAdd.1, b.1.1.toAdd.2.1, (0 : ZMod 3)) = b.1.1
            rw [← hb_z0]; rfl
        exact mem_bot.mpr (Subtype.ext (mem_bot.mp (hB.disjoint.le_bot ⟨hbA₀, b.2⟩))))
    have hle : Nat.card B ≤ Nat.card (Multiplicative (ZMod 3)) :=
      Nat.card_le_card_of_injective proj3 hproj3_inj
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hle; omega
  refine ⟨A, fun i ↦ ?_, fun i j ↦ ?_, fun i p hp hdvd ↦ ?_, hK_top, hexp_K, hno_compl, ?_⟩
  · fin_cases i
    · exact (isHomocyclic_iff_exists_fin_zmod _).mpr ⟨2, 3, by decide, ⟨eA₀⟩⟩
    · exact (isHomocyclic_iff_exists_fin_zmod _).mpr
        ⟨1, 9, by decide, ⟨zpowersMulEquivFinOneZMod9 hA₁_card⟩⟩
    · exact (isHomocyclic_iff_exists_fin_zmod _).mpr
        ⟨1, 9, by decide, ⟨zpowersMulEquivFinOneZMod9 hA₂_card⟩⟩
  · have h9 : ∀ k : Fin 3, Nat.card (A k) = 9 := fun k ↦ by
      fin_cases k <;> [exact hA₀_card; exact hA₁_card; exact hA₂_card]
    rw [h9 i, h9 j]
  · have h9 : Nat.card (A i) = 9 := by
      fin_cases i <;> [exact hA₀_card; exact hA₁_card; exact hA₂_card]
    have := card_nine_prime_ge_three h9 hp hdvd
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact this
  · exact Set.eq_empty_iff_forall_notMem.mpr fun B hB ↦
      hno_compl ⟨B, mem_commonComplements_iff.mp hB 0⟩

end HomocyclicCorollaries

end Papers.arxiv_2308_06559
