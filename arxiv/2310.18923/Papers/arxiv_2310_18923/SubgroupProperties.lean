module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v1, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18923.SubgroupType
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Subgroup.Pointwise

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Finite-Index, Free, and Conjugate Subgroups of `PSL(2, ℤ)`

Characterizations of finite-index, free, and conjugate subgroups of `PSL(2, ℤ)` in terms of
their Stallings graphs (Bassino, Nicaud, and Weil, `arXiv:2310.18923`, Section 2.2,
Proposition 2.4).
-/

namespace Papers.arxiv_2310_18923

public section

open scoped MatrixGroups Pointwise
/-! ### 3. Finite-Index, Free, and Conjugate Subgroups (Proposition 2.4) -/

private def rightCosetEquivQuotient (H : Subgroup PSL(2, ℤ)) :
    RightCoset H ≃ PSL(2, ℤ) ⧸ H where
  toFun q := Quotient.liftOn' q (fun g ↦ Quotient.mk'' g⁻¹) fun _ _ h ↦ Quotient.sound' <| by
    rw [QuotientGroup.rightRel_apply] at h; rw [QuotientGroup.leftRel_apply]
    simpa [inv_inv] using H.inv_mem h
  invFun q := Quotient.liftOn' q (fun g ↦ Quotient.mk'' g⁻¹) fun _ _ h ↦ Quotient.sound' <| by
    rw [QuotientGroup.leftRel_apply] at h; rw [QuotientGroup.rightRel_apply]
    simpa [inv_inv] using H.inv_mem h
  left_inv q := by induction q using Quotient.inductionOn' with | h g => simp
  right_inv q := by induction q using Quotient.inductionOn' with | h g => simp

/-- Proposition 2.4 (finite-index characterization): a subgroup $H \le \mathrm{PSL}_2(\mathbb{Z})$
has finite index iff it is finitely generated, its Stallings graph is `PSL`-cyclically reduced,
and $k_3 = 0$ (no isolated $b$-edges). -/
theorem finiteIndex_iff_stallings (H : Subgroup PSL(2, ℤ)) :
    H.FiniteIndex ↔
      ∃ hfg : Group.FG H, (stallingsGraph H).IsCyclicallyReduced ∧
        (subgroupCombType H hfg).k₃ = 0 := by
  classical
  constructor
  · intro hfi
    have : Finite (PSL(2, ℤ) ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    have : Finite (RightCoset H) := Finite.of_equiv _ (rightCosetEquivQuotient H).symm
    let _instFR : Fintype (RightCoset H) := Fintype.ofFinite _
    have hconnS : (schreierGraph H).IsConnected := by
      rw [PSLGraph.isConnected_iff]
      have hwa : ∀ {u v : RightCoset H} {w : List Letter}, (schreierGraph H).walk u w = some v →
          Relation.ReflTransGen (schreierGraph H).Adj u v := by
        intro u v w; induction w generalizing u with
        | nil => intro h; rw [PSLGraph.walk_nil, Option.some.injEq] at h; exact h ▸ .refl
        | cons l t ih =>
          intro h; rw [PSLGraph.walk_cons] at h
          rcases Option.bind_eq_some_iff.mp h with ⟨x, hs, ht⟩
          refine Relation.ReflTransGen.head ?_ (ih ht); rw [PSLGraph.adj_def]
          cases l with
          | a => exact Or.inl (by rwa [← PSLGraph.step_a])
          | b => exact Or.inr (Or.inl (by rwa [← PSLGraph.step_b]))
          | bInv => exact Or.inr (Or.inr (((schreierGraph H).step_bInv_eq_some_iff u x).mp hs))
      have hreach : ∀ q : RightCoset H,
          Relation.ReflTransGen (schreierGraph H).Adj (baseCoset H) q := fun q ↦ by
        induction q using Quotient.inductionOn' with
        | h g => exact hwa (by rw [schreierGraph_walk, evalWord_geodesicEquiv, baseCoset_def,
            rightCosetMul_mk, one_mul])
      exact ⟨⟨baseCoset H⟩, fun u v ↦ Relation.ReflTransGen.trans (by
        induction hreach u with
        | refl => exact .refl | @tail _ _ _ hbc ih => exact .head hbc.symm ih) (hreach v)⟩
    have hcrS : (schreierGraph H).IsCyclicallyReduced :=
      (PSLGraph.isCyclicallyReduced_iff _).mpr ⟨hconnS, fun q ↦
        ⟨(PSLGraph.hasA_iff _ q).mpr (by rw [schreierGraph_aEdge]; simp),
         (PSLGraph.hasB_iff _ q).mpr (Or.inl (by rw [schreierGraph_bEdge]; simp))⟩⟩
    have hredS := hcrS.isReduced (baseCoset H)
    have hacc : acceptedSubgroup (schreierGraph H) (baseCoset H) hredS = H := by
      ext g; rw [mem_acceptedSubgroup_iff, schreierGraph_walk_baseCoset_iff, evalWord_geodesicEquiv]
    have φ := stallingsGraph_acceptedSubgroup (schreierGraph H) (baseCoset H) hredS
    rw [hacc] at φ
    have : Finite (StallingsVert H) := Finite.of_equiv _ φ.toEquiv.symm
    let _instFS : Fintype (StallingsVert H) := Fintype.ofFinite _
    have hfg : Group.FG H := (stallingsGraph_finite_iff_fg H).mp this
    refine ⟨hfg, ?_, ?_⟩
    · rw [PSLGraph.isCyclicallyReduced_iff]
      refine ⟨((PSLGraph.isReduced_iff _ _).mp (stallingsGraph_isReduced H)).1, fun v ↦ ?_⟩
      have hAB := ((PSLGraph.isCyclicallyReduced_iff _).mp hcrS).2 (φ.toEquiv v)
      refine ⟨?_, ?_⟩
      · rw [PSLGraph.hasA_iff] at hAB ⊢
        rw [← Option.isSome_map (f := φ.toEquiv), ← φ.map_aEdge v]; exact hAB.1
      · rw [PSLGraph.hasB_iff] at hAB ⊢
        rcases hAB.2 with hb | ⟨u, hbu⟩
        · left; rw [← Option.isSome_map (f := φ.toEquiv), ← φ.map_bEdge v]; exact hb
        · right; refine ⟨φ.toEquiv.symm u, ?_⟩
          have h1 := φ.map_bEdge (φ.toEquiv.symm u); rw [Equiv.apply_symm_apply, hbu] at h1
          rcases Option.map_eq_some_iff.mp h1.symm with ⟨z, hz, hzv⟩
          rwa [φ.toEquiv.injective hzv] at hz
    · rw [subgroupCombType_eq H hfg, φ.toIso.combType_eq, PSLGraph.combType_k₃,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro q _ ⟨_, _, _, hbw⟩; rw [schreierGraph_bEdge] at hbw; simp at hbw
  · rintro ⟨hfg, hcr, hk₃⟩
    have : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hfg
    let _instFS : Fintype (StallingsVert H) := Fintype.ofFinite _
    rw [subgroupCombType_eq H hfg, PSLGraph.combType_k₃, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at hk₃
    have hAtot : ∀ v : StallingsVert H, ((stallingsGraph H).aEdge v).isSome := fun v ↦
      (PSLGraph.hasA_iff _ v).mp (((PSLGraph.isCyclicallyReduced_iff _).mp hcr).2 v).1
    have hBtot : ∀ v : StallingsVert H, ((stallingsGraph H).bEdge v).isSome := fun v ↦ by
      rcases (PSLGraph.hasB_iff _ v).mp (((PSLGraph.isCyclicallyReduced_iff _).mp hcr).2 v).2 with
        hb | ⟨u, hbu⟩
      · exact hb
      · cases hbv : (stallingsGraph H).bEdge v with
        | some _ => simp
        | none =>
          exfalso; have huv : u ≠ v := fun h ↦ by subst h; rw [hbu] at hbv; simp at hbv
          exact hk₃ (Finset.mem_univ u) ⟨v, huv.symm, hbu, hbv⟩
    let fA (v : StallingsVert H) := ((stallingsGraph H).aEdge v).get (hAtot v)
    let fB (v : StallingsVert H) := ((stallingsGraph H).bEdge v).get (hBtot v)
    have hfA : ∀ v, (stallingsGraph H).aEdge v = some (fA v) := fun v ↦ (Option.some_get _).symm
    have hfB : ∀ v, (stallingsGraph H).bEdge v = some (fB v) := fun v ↦ (Option.some_get _).symm
    have hfA2 : ∀ v, fA (fA v) = v := fun v ↦
      Option.some.inj ((hfA _).symm.trans ((stallingsGraph H).aEdge_symm (hfA v)))
    have hfB3 : ∀ v, fB (fB (fB v)) = v := fun v ↦
      Option.some.inj ((hfB _).symm.trans ((stallingsGraph H).bEdge_tri (hfB v) (hfB (fB v))))
    let pA : Equiv.Perm (StallingsVert H) := ⟨fA, fA, hfA2, hfA2⟩
    let pB : Equiv.Perm (StallingsVert H) := ⟨fB, fun v ↦ fB (fB v), hfB3, hfB3⟩
    have hpA2 : (MulOpposite.op pA) ^ 2 = 1 := by
      rw [← MulOpposite.op_pow, ← MulOpposite.op_one]; congr 1; ext v; simp [sq, pA, hfA2]
    have hpB3 : (MulOpposite.op pB) ^ 3 = 1 := by
      rw [← MulOpposite.op_pow, ← MulOpposite.op_one]; congr 1; ext v; simp [pow_succ, pB, hfB3]
    let ρ : PSL(2, ℤ) →* (Equiv.Perm (StallingsVert H))ᵐᵒᵖ :=
      (Monoid.Coprod.lift (ModularGroup.cyclicZModHom 2 (MulOpposite.op pA) hpA2)
        (ModularGroup.cyclicZModHom 3 (MulOpposite.op pB) hpB3)).comp
        ModularGroup.psl2zCoprodEquiv.symm.toMonoidHom
    let act (v : StallingsVert H) (g : PSL(2, ℤ)) : StallingsVert H := (MulOpposite.unop (ρ g)) v
    have hact_mul : ∀ v g₁ g₂, act v (g₁ * g₂) = act (act v g₁) g₂ := fun v g₁ g₂ ↦ by
      simp [act, map_mul]
    have hact_one : ∀ v, act v 1 = v := fun v ↦ by simp [act]
    have hact_A : ∀ v, act v genA = fA v := fun v ↦ by
      dsimp only [act, ρ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [genA_def, ModularGroup.psl2zCoprodEquiv_symm_coe_S, Monoid.Coprod.lift_apply_inl,
        ModularGroup.cyclicZModHom_apply]; simp [show ZMod.val (1 : ZMod 2) = 1 by decide, pA]
    have hact_B : ∀ v, act v genB = fB v := fun v ↦ by
      dsimp only [act, ρ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [genB_def, ModularGroup.psl2zCoprodEquiv_symm_coe_T_mul_coe_S,
        Monoid.Coprod.lift_apply_inr, ModularGroup.cyclicZModHom_apply]
      simp [show ZMod.val (1 : ZMod 3) = 1 by decide, pB]
    have hwalk : ∀ (w : List Letter) (v : StallingsVert H),
        (stallingsGraph H).walk v w = some (act v (evalWord w)) := by
      intro w; induction w with
      | nil => intro v; simp [hact_one]
      | cons l t ih =>
        intro v; rw [PSLGraph.walk_cons, evalWord_cons, hact_mul]
        have hs : (stallingsGraph H).step v l = some (act v (evalLetter l)) := by
          cases l with
          | a => rw [PSLGraph.step_a, evalLetter_a, hact_A, hfA]
          | b => rw [PSLGraph.step_b, evalLetter_b, hact_B, hfB]
          | bInv =>
            rw [PSLGraph.step_bInv_eq_some_iff, evalLetter_bInv, genB_inv, sq, hact_mul, hact_B,
              hact_B, hfB, hfB3]
        rw [hs, Option.bind_some, ih]
    have hstab : ∀ g : PSL(2, ℤ), g ∈ H ↔ act (stallingsRoot H) g = stallingsRoot H := fun g ↦ by
      rw [mem_iff_walk_stallingsGraph, hwalk, evalWord_geodesicEquiv, Option.some.injEq]
    let emb : PSL(2, ℤ) ⧸ H → StallingsVert H := fun q ↦
      Quotient.liftOn' q (fun g ↦ act (stallingsRoot H) g⁻¹) fun a b h ↦ by
        rw [QuotientGroup.leftRel_apply] at h
        simpa [← hact_mul, mul_assoc] using congr_arg (fun v ↦ act v b⁻¹) ((hstab (a⁻¹ * b)).mp h)
    have hemb_inj : Function.Injective emb := fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn' with
      | h a =>
        induction q₂ using Quotient.inductionOn' with
        | h b =>
          apply Quotient.sound'; rw [QuotientGroup.leftRel_apply, hstab]
          have h1 : act (stallingsRoot H) a⁻¹ = act (stallingsRoot H) b⁻¹ := h
          simpa [← hact_mul, mul_assoc, hact_one] using congr_arg (fun v ↦ act v b) h1
    have : Finite (PSL(2, ℤ) ⧸ H) := Finite.of_injective emb hemb_inj
    exact Subgroup.finiteIndex_of_finite_quotient

private lemma freeGroup_torsion_free {X : Type*} :
    ∀ (x : FreeGroup X) {n : ℕ}, 0 < n → x ^ n = 1 → x = 1 := by
  classical
  suffices ∀ (k : ℕ) (x : FreeGroup X), (FreeGroup.toWord x).length ≤ k →
      ∀ {n : ℕ}, 0 < n → x ^ n = 1 → x = 1 from
    fun x {n} hn hx ↦ this (FreeGroup.toWord x).length x le_rfl hn hx
  intro k; induction k with
  | zero =>
    intro x hlen _ _ _
    rw [← FreeGroup.mk_toWord (x := x), List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)]; rfl
  | succ k ih =>
    intro x hlen n hn hxn
    cases hw : FreeGroup.toWord x with
    | nil => rw [← FreeGroup.mk_toWord (x := x), hw]; rfl
    | cons c t =>
      have hred : FreeGroup.IsReduced (c :: t) := hw ▸ FreeGroup.isReduced_toWord (x := x)
      by_cases hcyc : ∀ d ∈ (c :: t).getLast?, d.1 = c.1 → d.2 = c.2
      · have hmk_pow : ∀ (L : List (X × Bool)) (m : ℕ),
            (FreeGroup.mk L) ^ m = FreeGroup.mk (List.replicate m L).flatten := fun L m ↦ by
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [pow_succ', ihm, List.replicate_succ, List.flatten_cons, FreeGroup.mul_mk]
        have hredn : ∀ m, FreeGroup.IsReduced (List.replicate m (c :: t)).flatten := fun m ↦ by
          induction m with
          | zero => exact List.isChain_nil
          | succ m ihm =>
            rw [List.replicate_succ, List.flatten_cons]; cases m with
            | zero => simpa using hred
            | succ m' =>
              rw [FreeGroup.IsReduced, List.isChain_append]
              refine ⟨hred, ihm, fun a ha b hb ↦ ?_⟩
              rw [List.replicate_succ, List.flatten_cons, List.cons_append] at hb
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
              subst hb; intro h1; exact hcyc a ha h1
        have htw := congr_arg FreeGroup.toWord
          (((by rw [← FreeGroup.mk_toWord (x := x), hw, hmk_pow] :
            x ^ n = FreeGroup.mk (List.replicate n (c :: t)).flatten)).symm.trans hxn)
        rw [FreeGroup.toWord_mk, (hredn n).reduce_eq, FreeGroup.toWord_one] at htw
        cases n with | zero => omega | succ _ => simp [List.replicate_succ] at htw
      · push Not at hcyc; rcases hcyc with ⟨d, hd, h1, h2⟩
        cases hrev : t.reverse with
        | nil =>
          have ht : t = [] := List.reverse_eq_nil_iff.mp hrev; subst ht
          simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hd
          exact absurd (congr_arg Prod.snd hd).symm h2
        | cons d' r =>
          have ht : t = r.reverse ++ [d'] := by simpa using congr_arg List.reverse hrev
          have hdd : d = d' := by
            rw [ht, show c :: (r.reverse ++ [d']) = (c :: r.reverse) ++ [d'] from rfl,
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil d' []),
              List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hd; exact hd.symm
          subst hdd
          let y : FreeGroup X := FreeGroup.mk r.reverse
          have hred_r : FreeGroup.IsReduced r.reverse :=
            (List.isChain_append.mp (List.IsChain.tail (ht ▸ hred))).1
          have hlen_y : (FreeGroup.toWord y).length ≤ k := by
            rw [FreeGroup.toWord_mk, hred_r.reduce_eq, List.length_reverse]
            rw [hw, ht] at hlen; simp at hlen; omega
          have hxc : x = FreeGroup.mk [c] * y * (FreeGroup.mk [c])⁻¹ := by
            have hd' : FreeGroup.mk [d] = (FreeGroup.mk [c])⁻¹ := by
              rcases c with ⟨cx, cb⟩; rcases d with ⟨dx, db⟩
              cases cb <;> cases db <;> simp_all [FreeGroup.inv_mk, FreeGroup.invRev]
            rw [← FreeGroup.mk_toWord (x := x), hw, ht, ← hd', FreeGroup.mul_mk, FreeGroup.mul_mk]
            simp
          have hyn : y ^ n = 1 := by
            have h1' : FreeGroup.mk [c] * y ^ n * (FreeGroup.mk [c])⁻¹ = 1 := by
              rw [← conj_pow, ← hxc, hxn]
            calc y ^ n = (FreeGroup.mk [c])⁻¹ *
                  (FreeGroup.mk [c] * y ^ n * (FreeGroup.mk [c])⁻¹) * FreeGroup.mk [c] := by group
              _ = 1 := by rw [h1']; group
          rw [hxc, ih y hlen_y hn hyn, mul_one, mul_inv_cancel]

/-- Proposition 2.4 (freeness characterization): a finitely generated subgroup
$H \le \mathrm{PSL}_2(\mathbb{Z})$ is free iff its combinatorial type has $\ell_2 = 0$ and
$\ell_3 = 0$ (no loops). -/
theorem isFreeGroup_iff_stallings (H : Subgroup PSL(2, ℤ)) (hfg : Group.FG H) :
    IsFreeGroup H ↔
      (subgroupCombType H hfg).l₂ = 0 ∧ (subgroupCombType H hfg).l₃ = 0 := by
  classical
  set τ := subgroupCombType H hfg
  have : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hfg
  let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
  obtain ⟨r, hiso⟩ : ∃ r : ℕ, HasIsomType H ⟨τ.l₂, τ.l₃, r⟩ := by
    by_cases hcr : (stallingsGraph H).IsCyclicallyReduced
    · rcases hasIsomType_of_isCyclicallyReduced H hfg hcr with ⟨r, hiso, _⟩
      exact ⟨r, hiso⟩
    · by_cases h1 : τ.n = 1
      · exact ⟨0, (hasIsomType_of_size_one H hfg h1).1⟩
      · have h2 : 2 ≤ τ.n := by
          have hpos : 0 < τ.n := by
            dsimp only [τ]; rw [subgroupCombType_eq H hfg, PSLGraph.combType_n]
            exact Fintype.card_pos_iff.mpr ⟨stallingsRoot H⟩
          omega
        have h2G : 2 ≤ (stallingsGraph H).combType.n := by
          rw [← subgroupCombType_eq H hfg]; exact h2
        rcases PSLGraph.hasA_xor_hasB_of_not_cr (stallingsGraph H) (stallingsRoot H)
            (stallingsGraph_isReduced H) h2G hcr with
          ⟨hA, _⟩ | ⟨_, hB⟩
        · rcases hasIsomType_of_not_cr_hasA H hfg h2 hcr hA with ⟨r, hiso, _⟩
          exact ⟨r, hiso⟩
        · rcases hasIsomType_of_not_cr_hasB H hfg h2 hcr hB with ⟨r, hiso, _⟩
          exact ⟨r, hiso⟩
  rcases (hasIsomType_def _ _).mp hiso with ⟨eH⟩
  constructor
  · intro hfree
    have eF : ModelGroup ⟨τ.l₂, τ.l₃, r⟩ ≃* FreeGroup (IsFreeGroup.Generators H) :=
      eH.symm.trans (IsFreeGroup.toFreeGroup (G := H))
    refine ⟨?_, ?_⟩
    · by_contra hl₂
      let i0 : Fin τ.l₂ := ⟨0, Nat.pos_of_ne_zero hl₂⟩
      let f0 : Multiplicative (ZMod 2) →* ModelGroup ⟨τ.l₂, τ.l₃, r⟩ :=
        Monoid.CoprodI.of (M := ModelFactor ⟨τ.l₂, τ.l₃, r⟩) (i := .inl i0)
      have hz2 : (eF (f0 (Multiplicative.ofAdd (1 : ZMod 2)))) ^ 2 = 1 := by
        rw [← map_pow, ← map_pow, ← ofAdd_nsmul, show (2 : ℕ) • (1 : ZMod 2) = 0 by decide]
        change eF (f0 1) = 1; rw [map_one, map_one]
      have hz1 : f0 (Multiplicative.ofAdd (1 : ZMod 2)) = f0 1 := by
        rw [map_one f0]
        exact eF.injective (by rw [eF.map_one]; exact freeGroup_torsion_free _ (by omega) hz2)
      have hof : Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
        Monoid.CoprodI.of_injective (M := ModelFactor ⟨τ.l₂, τ.l₃, r⟩) (.inl i0) hz1
      exact absurd (congr_arg Multiplicative.toAdd hof) (by decide)
    · by_contra hl₃
      let j0 : Fin τ.l₃ := ⟨0, Nat.pos_of_ne_zero hl₃⟩
      let f0 : Multiplicative (ZMod 3) →* ModelGroup ⟨τ.l₂, τ.l₃, r⟩ :=
        Monoid.CoprodI.of (M := ModelFactor ⟨τ.l₂, τ.l₃, r⟩) (i := .inr (.inl j0))
      have hz3 : (eF (f0 (Multiplicative.ofAdd (1 : ZMod 3)))) ^ 3 = 1 := by
        rw [← map_pow, ← map_pow, ← ofAdd_nsmul, show (3 : ℕ) • (1 : ZMod 3) = 0 by decide]
        change eF (f0 1) = 1; rw [map_one, map_one]
      have hz1 : f0 (Multiplicative.ofAdd (1 : ZMod 3)) = f0 1 := by
        rw [map_one f0]
        exact eF.injective (by rw [eF.map_one]; exact freeGroup_torsion_free _ (by omega) hz3)
      have hof : Multiplicative.ofAdd (1 : ZMod 3) = 1 :=
        Monoid.CoprodI.of_injective (M := ModelFactor ⟨τ.l₂, τ.l₃, r⟩) (.inr (.inl j0)) hz1
      exact absurd (congr_arg Multiplicative.toAdd hof) (by decide)
  · rintro ⟨hl₂, hl₃⟩; rw [hl₂, hl₃] at eH
    let hom : ∀ i, ModelFactor ⟨0, 0, r⟩ i →* FreeGroup (Fin r)
      | .inl i => Fin.elim0 i
      | .inr (.inl j) => Fin.elim0 j
      | .inr (.inr _) => MonoidHom.id _
    let ofF : FreeGroup (Fin r) →* ModelGroup ⟨0, 0, r⟩ :=
      Monoid.CoprodI.of (M := ModelFactor ⟨0, 0, r⟩) (i := .inr (.inr ()))
    have hleft : Function.LeftInverse ofF (Monoid.CoprodI.lift hom) := fun x ↦ by
      change (ofF.comp (Monoid.CoprodI.lift hom)) x = MonoidHom.id _ x
      congr 1; apply Monoid.CoprodI.ext_hom; rintro (i | j | u)
      · exact Fin.elim0 i
      · exact Fin.elim0 j
      · cases u; change (ofF.comp (Monoid.CoprodI.lift hom)).comp ofF = (MonoidHom.id _).comp ofF
        ext k; dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        rw [show Monoid.CoprodI.lift hom (ofF (FreeGroup.of k)) =
            hom (.inr (.inr ())) (FreeGroup.of k) from
          Monoid.CoprodI.lift_of (M := ModelFactor ⟨0, 0, r⟩) hom (i := .inr (.inr ()))
            (FreeGroup.of k)]
        rfl
    let eM : ModelGroup ⟨0, 0, r⟩ ≃* FreeGroup (Fin r) :=
      { toFun := Monoid.CoprodI.lift hom, invFun := ofF, left_inv := hleft
        right_inv := fun w ↦ by
          rw [show Monoid.CoprodI.lift hom (ofF w) = hom (.inr (.inr ())) w from
            Monoid.CoprodI.lift_of (M := ModelFactor ⟨0, 0, r⟩) hom (i := .inr (.inr ())) w]
          rfl
        map_mul' := map_mul _ }
    exact IsFreeGroup.ofMulEquiv (eH.trans eM).symm

/-- Proposition 2.4: every free `PSL`-cyclically reduced finitely generated subgroup has even
size. -/
theorem even_size_of_free_cr (H : Subgroup PSL(2, ℤ)) (hfree : IsFreeGroup H) (hfg : Group.FG H)
    (hcr : (stallingsGraph H).IsCyclicallyReduced) :
    2 ∣ (subgroupCombType H hfg).n := by
  classical
  have : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hfg
  let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
  have h0 := (isFreeGroup_iff_stallings H hfg).mp hfree
  rw [subgroupCombType_eq H hfg] at h0 ⊢
  exact (PSLGraph.even_size_of_free_cr (stallingsGraph H) (stallingsRoot H)
    (stallingsGraph_isReduced H) hcr h0.1 h0.2).1

/-- Proposition 2.4: every free finite-index subgroup of `PSL(2, ℤ)` is finitely generated and
`PSL`-cyclically reduced, has size divisible by $6$, and has combinatorial type
$(n, n/2, 0, 0, 0)$. -/
theorem free_finiteIndex_combType (H : Subgroup PSL(2, ℤ)) (hfree : IsFreeGroup H)
    (hfi : H.FiniteIndex) :
    ∃ hfg : Group.FG H, (stallingsGraph H).IsCyclicallyReduced ∧
      6 ∣ (subgroupCombType H hfg).n ∧
      subgroupCombType H hfg =
        ⟨(subgroupCombType H hfg).n, (subgroupCombType H hfg).n / 2, 0, 0, 0⟩ := by
  classical
  rcases (finiteIndex_iff_stallings H).mp hfi with ⟨hfg, hcr, hk₃⟩
  have : Finite (StallingsVert H) := (stallingsGraph_finite_iff_fg H).mpr hfg
  let _instF : Fintype (StallingsVert H) := Fintype.ofFinite _
  have h0 := (isFreeGroup_iff_stallings H hfg).mp hfree
  refine ⟨hfg, hcr, ?_⟩
  rw [subgroupCombType_eq H hfg] at h0 hk₃ ⊢
  exact PSLGraph.free_finiteIndex_combType (stallingsGraph H) (stallingsRoot H)
    (stallingsGraph_isReduced H) hcr hk₃ h0.1 h0.2

private lemma invWord_length (w : List Letter) : (invWord w).length = w.length := by
  induction w with
  | nil => simp [invWord_nil]
  | cons l t ih => rw [invWord_cons, List.length_append, List.length_singleton, ih]; rfl

private lemma geod_replicate {u : List Letter} (hu : IsGeodesic u) (hne : u ≠ [])
    (hcyc : ∀ x ∈ u.getLast?, ∀ y ∈ u.head?, x.isA ≠ y.isA) : ∀ k : ℕ, 0 < k →
    IsGeodesic (List.replicate k u).flatten ∧
    (List.replicate k u).flatten.length = k * u.length ∧
    (List.replicate k u).flatten.head? = u.head? := by
  intro k hk; induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [hu]
    | succ k' =>
      have ih' := ih (by omega); rw [List.replicate_succ, List.flatten_cons]
      refine ⟨by rw [isGeodesic_def, List.isChain_append]
                 exact ⟨(isGeodesic_def _).mp hu, (isGeodesic_def _).mp ih'.1,
                   fun x hx y hy ↦ hcyc x hx y (ih'.2.2 ▸ hy)⟩,
        by rw [List.length_append, ih'.2.1]; ring, List.head?_append_of_ne_nil _ hne⟩

private lemma exists_prefix_geod_mul :
    ∀ (B A : List Letter), IsGeodesic A → IsGeodesic B → B.length < A.length →
      ∃ Q : List Letter, IsGeodesic Q ∧ evalWord Q = evalWord A * evalWord B ∧
        Q ≠ [] ∧ Q.head? = A.head?
  | [], A, hA, _, hlt => ⟨A, hA, by simp, fun h0 ↦ by simp [h0] at hlt, rfl⟩
  | l₂ :: B', A, hA, hB, hlt => by
    have hAne : A ≠ [] := fun h0 ↦ by simp [h0] at hlt
    obtain ⟨A', l₁, rfl⟩ : ∃ A' l₁, A = A' ++ [l₁] := by
      cases hrev : A.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hAne
      | cons l₁ r => exact ⟨r.reverse, l₁, by simpa using congr_arg List.reverse hrev⟩
    have hA'_geod : IsGeodesic A' :=
      (isGeodesic_def _).mpr (List.isChain_append.mp ((isGeodesic_def _).mp hA)).1
    have hA'_last : ∀ x ∈ A'.getLast?, x.isA ≠ l₁.isA := fun x hx ↦
      (List.isChain_append.mp ((isGeodesic_def _).mp hA)).2.2 x hx l₁ rfl
    have hB'_geod : IsGeodesic B' :=
      (isGeodesic_def _).mpr (List.IsChain.tail ((isGeodesic_def _).mp hB))
    have hA'_len : B'.length < A'.length := by simp at hlt; omega
    have hA'_ne : A' ≠ [] := fun h0 ↦ by simp [h0] at hA'_len
    have hhead_eq : A'.head? = (A' ++ [l₁]).head? := by
      cases A' with | nil => exact absurd rfl hA'_ne | cons _ _ => rfl
    by_cases hdiff : l₁.isA ≠ l₂.isA
    · refine ⟨(A' ++ [l₁]) ++ l₂ :: B', ?_, evalWord_append _ _, by simp, ?_⟩
      · rw [isGeodesic_def, List.isChain_append]
        refine ⟨(isGeodesic_def _).mp hA, (isGeodesic_def _).mp hB, fun x hx y hy ↦ ?_⟩
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil l₁ []), List.getLast?_singleton,
          Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy]; exact hdiff
      · cases A' with | nil => exact absurd rfl hA'_ne | cons _ _ => rfl
    · push Not at hdiff
      by_cases hinv : l₂ = l₁.inv
      · rcases exists_prefix_geod_mul B' A' hA'_geod hB'_geod hA'_len with ⟨Q, hQ, hev, hQne, hQh⟩
        refine ⟨Q, hQ, ?_, hQne, hQh.trans hhead_eq⟩
        rw [hev, hinv, evalWord_append, evalWord_cons, evalWord_cons, evalWord_nil, mul_one,
          evalLetter_inv]; group
      · have hmerge : evalLetter l₁ * evalLetter l₂ = evalLetter l₁.inv := by
          have hll : (l₁ = .b ∧ l₂ = .b) ∨ (l₁ = .bInv ∧ l₂ = .bInv) := by
            cases l₁ <;> cases l₂ <;> simp_all
          rcases hll with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ <;> rw [hl1, hl2]
          · rw [evalLetter_b, Letter.inv_b, evalLetter_bInv, genB_inv, sq]
          · rw [evalLetter_bInv, Letter.inv_bInv, evalLetter_b, genB_inv]
            calc (genB ^ 2) * (genB ^ 2) = genB ^ 3 * genB := by group
              _ = genB := by rw [genB_cube, one_mul]
        have hAi_geod : IsGeodesic (A' ++ [l₁.inv]) := by
          rw [isGeodesic_def, List.isChain_append]
          refine ⟨(isGeodesic_def _).mp hA'_geod, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
          rw [Letter.isA_inv]; exact hA'_last x hx
        rcases exists_prefix_geod_mul B' (A' ++ [l₁.inv]) hAi_geod hB'_geod (by simp; omega) with
          ⟨Q, hQ, hev, hQne, hQh⟩
        have hhead_i : (A' ++ [l₁.inv]).head? = (A' ++ [l₁]).head? := by
          cases A' with | nil => exact absurd rfl hA'_ne | cons _ _ => rfl
        refine ⟨Q, hQ, ?_, hQne, hQh.trans hhead_i⟩
        rw [hev, evalWord_append, evalWord_append, evalWord_cons, evalWord_cons, evalWord_cons,
          evalWord_nil, mul_one, ← hmerge]; group

private lemma exists_geodCycle_of_cr {V : Type*} [Finite V] (Γ : PSLGraph V) (root : V)
    (hΓ : Γ.IsReduced root) (hcr : Γ.IsCyclicallyReduced) (b : Bool) :
    ∃ u : List Letter, IsGeodesic u ∧ Γ.walk root u = some root ∧ u ≠ [] ∧
      ∀ c ∈ u.head?, c.isA = b := by
  classical
  have hstep : ∀ (v : V) (c : Bool), ∃ l u, l.isA = c ∧ Γ.step v l = some u := fun v c ↦ by
    have hAB := ((PSLGraph.isCyclicallyReduced_iff Γ).mp hcr).2 v
    cases c with
    | true =>
      rcases Option.isSome_iff_exists.mp ((PSLGraph.hasA_iff Γ v).mp hAB.1) with ⟨u, ha⟩
      exact ⟨.a, u, Letter.isA_a, by rwa [PSLGraph.step_a]⟩
    | false =>
      rcases (PSLGraph.hasB_iff Γ v).mp hAB.2 with hb | ⟨u, hbu⟩
      · rcases Option.isSome_iff_exists.mp hb with ⟨u, hbv⟩
        exact ⟨.b, u, Letter.isA_b, by rwa [PSLGraph.step_b]⟩
      · exact ⟨.bInv, u, Letter.isA_bInv, (Γ.step_bInv_eq_some_iff v u).mpr hbu⟩
  let seq : ℕ → V := fun n ↦
    Nat.rec root (fun k v ↦ (hstep v (if k % 2 = 0 then b else !b)).choose_spec.choose) n
  let letAt (k : ℕ) : Letter := (hstep (seq k) (if k % 2 = 0 then b else !b)).choose
  have hlet_isA : ∀ k, (letAt k).isA = if k % 2 = 0 then b else !b := fun k ↦
    (hstep (seq k) (if k % 2 = 0 then b else !b)).choose_spec.choose_spec.1
  have hlet_step : ∀ k, Γ.step (seq k) (letAt k) = some (seq (k + 1)) := fun k ↦
    (hstep (seq k) (if k % 2 = 0 then b else !b)).choose_spec.choose_spec.2
  have hseg : ∀ (s m : ℕ),
      Γ.walk (seq s) ((List.range m).map fun k ↦ letAt (s + k)) = some (seq (s + m)) ∧
      IsGeodesic ((List.range m).map fun k ↦ letAt (s + k)) ∧
      (∀ c ∈ ((List.range m).map fun k ↦ letAt (s + k)).head?,
        c.isA = if s % 2 = 0 then b else !b) ∧
      (∀ c ∈ ((List.range m).map fun k ↦ letAt (s + k)).getLast?,
        c.isA = if (s + m - 1) % 2 = 0 then b else !b) := by
    intro s m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show (List.range (m + 1)).map (fun k ↦ letAt (s + k)) =
          (List.range m).map (fun k ↦ letAt (s + k)) ++ [letAt (s + m)] by
        rw [List.range_succ, List.map_append, List.map_singleton]]
      refine ⟨by rw [PSLGraph.walk_append, ih.1, Option.bind_some, PSLGraph.walk_cons, hlet_step,
          Option.bind_some, PSLGraph.walk_nil, Nat.add_assoc], ?_, ?_, ?_⟩
      · rw [isGeodesic_def, List.isChain_append]
        refine ⟨(isGeodesic_def _).mp ih.2.1, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
        have hm0 : 0 < m := by cases m with | zero => simp at hx | succ _ => omega
        rw [ih.2.2.2 x hx, hlet_isA]; have : (s + m - 1) % 2 ≠ (s + m) % 2 := by omega
        split_ifs <;> first | omega | (cases b <;> simp)
      · intro c hc; cases m with
        | zero =>
          simp only [List.range_zero, List.map_nil, List.nil_append, List.head?_cons,
            Option.mem_def, Option.some.injEq] at hc; rw [← hc, add_zero, hlet_isA]
        | succ m' => rw [List.head?_append_of_ne_nil _ (by simp)] at hc; exact ih.2.2.1 c hc
      · intro c hc
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []), List.getLast?_singleton,
          Option.mem_def, Option.some.injEq] at hc; rw [← hc, hlet_isA]; simp
  obtain ⟨i, j, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (seq k, decide (k % 2 = 0)))
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  have hseq_eq : seq i = seq j := congr_arg Prod.fst heq
  have hmod_eq : i % 2 = 0 ↔ j % 2 = 0 := by
    simpa [decide_eq_decide] using congr_arg Prod.snd heq
  let P := (List.range i).map fun k ↦ letAt (0 + k)
  let C := (List.range (j - i)).map fun k ↦ letAt (i + k)
  have hP := hseg 0 i; have hC := hseg i (j - i)
  have hP_walk : Γ.walk root P = some (seq i) := by simpa [P, seq] using hP.1
  have hC_walk : Γ.walk (seq i) C = some (seq i) := by
    have h1 := hC.1; rw [show i + (j - i) = j by omega, ← hseq_eq] at h1; exact h1
  have hC_ne : C ≠ [] := by simp [C]; omega
  have hCC_alt : ∀ x ∈ C.getLast?, ∀ y ∈ C.head?, x.isA ≠ y.isA := fun x hx y hy ↦ by
    rw [hC.2.2.2 x hx, hC.2.2.1 y hy]
    have : ¬ ((i + (j - i) - 1) % 2 = 0 ↔ i % 2 = 0) := by omega
    split_ifs <;> first | tauto | (cases b <;> simp)
  have hCk_rep := geod_replicate hC.2.1 hC_ne hCC_alt (i + 1) (by omega)
  have hCk_walk : ∀ k, Γ.walk (seq i) (List.replicate k C).flatten = some (seq i) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, PSLGraph.walk_append, hC_walk,
        Option.bind_some, ih]
  let U := P ++ (List.replicate (i + 1) C).flatten
  have hU_geod : IsGeodesic U := by
    rw [isGeodesic_def, List.isChain_append]
    refine ⟨(isGeodesic_def _).mp hP.2.1, (isGeodesic_def _).mp hCk_rep.1, fun x hx y hy ↦ ?_⟩
    have hi0 : 0 < i := by cases i with | zero => simp [P] at hx | succ _ => omega
    rw [hP.2.2.2 x hx, hC.2.2.1 y (hCk_rep.2.2 ▸ hy)]
    have : (0 + i - 1) % 2 ≠ i % 2 := by omega
    split_ifs <;> first | omega | (cases b <;> simp)
  have hU_len : (invWord P).length < U.length := by
    dsimp only [U]; rw [invWord_length, List.length_append, hCk_rep.2.1]
    have h1 : 1 ≤ (i + 1) * C.length := Nat.mul_pos (by omega) (List.length_pos_of_ne_nil hC_ne)
    dsimp only [C] at h1; omega
  have hU_head : ∀ c ∈ U.head?, c.isA = b := fun c hc ↦ by
    dsimp only [U] at hc; cases hi : i with
    | zero =>
      have hP0 : P = [] := by simp [P, hi]
      rw [hP0, List.nil_append] at hc; simpa [hi] using hC.2.2.1 c (hCk_rep.2.2 ▸ hc)
    | succ i' =>
      rw [List.head?_append_of_ne_nil _ (by simp [P, hi])] at hc; simpa using hP.2.2.1 c hc
  rcases exists_prefix_geod_mul (invWord P) U hU_geod hP.2.1.invWord hU_len with
    ⟨Q, hQ_geod, hQ_ev, hQ_ne, hQ_head⟩
  have hQ_walk : Γ.walk root Q = some root := by
    have hmem : evalWord Q ∈ acceptedSubgroup Γ root hΓ := by
      rw [hQ_ev, ← evalWord_append]
      exact evalWord_mem_acceptedSubgroup_of_walk Γ root hΓ (by
        rw [PSLGraph.walk_append, PSLGraph.walk_append, hP_walk, Option.bind_some, hCk_walk,
          Option.bind_some, Γ.walk_invWord hP_walk])
    have h2 := (mem_acceptedSubgroup_iff Γ root hΓ (evalWord Q)).mp hmem
    rwa [geodesicEquiv_evalWord Q hQ_geod] at h2
  exact ⟨Q, hQ_geod, hQ_walk, hQ_ne, fun c hc ↦ hU_head c (hQ_head ▸ hc)⟩

private lemma iso_walk {V₁ V₂ : Type*} {Γ₁ : PSLGraph V₁} {Γ₂ : PSLGraph V₂} (φ : Γ₁.Iso Γ₂)
    (v : V₁) (w : List Letter) : Γ₂.walk (φ.toEquiv v) w = (Γ₁.walk v w).map φ.toEquiv := by
  have hstep : ∀ (x : V₁) (l : Letter),
      Γ₂.step (φ.toEquiv x) l = (Γ₁.step x l).map φ.toEquiv := fun x l ↦ by
    cases l with
    | a => rw [PSLGraph.step_a, PSLGraph.step_a, φ.map_aEdge]
    | b => rw [PSLGraph.step_b, PSLGraph.step_b, φ.map_bEdge]
    | bInv =>
      cases h1 : Γ₁.step x .bInv with
      | some u =>
        rw [Option.map_some, PSLGraph.step_bInv_eq_some_iff, φ.map_bEdge,
          (Γ₁.step_bInv_eq_some_iff x u).mp h1, Option.map_some]
      | none =>
        rw [Option.map_none]; cases h2 : Γ₂.step (φ.toEquiv x) .bInv with
        | none => rfl
        | some z =>
          exfalso; have hbz := (Γ₂.step_bInv_eq_some_iff (φ.toEquiv x) z).mp h2
          rw [← φ.toEquiv.apply_symm_apply z, φ.map_bEdge] at hbz
          rcases Option.map_eq_some_iff.mp hbz with ⟨u, hbu, hu⟩
          rw [φ.toEquiv.injective hu] at hbu
          have := (Γ₁.step_bInv_eq_some_iff x (φ.toEquiv.symm z)).mpr hbu
          rw [h1] at this; simp at this
  induction w generalizing v with
  | nil => simp
  | cons l t ih =>
    rw [PSLGraph.walk_cons, PSLGraph.walk_cons, hstep v l]
    cases Γ₁.step v l with | none => rfl | some z => simp [ih z]

private def isoSymm {V₁ V₂ : Type*} {Γ₁ : PSLGraph V₁} {Γ₂ : PSLGraph V₂} (φ : Γ₁.Iso Γ₂) :
    Γ₂.Iso Γ₁ where
  toEquiv := φ.toEquiv.symm
  map_aEdge v := by
    have h := congr_arg (Option.map φ.toEquiv.symm) (φ.map_aEdge (φ.toEquiv.symm v))
    rw [Equiv.apply_symm_apply, Option.map_map] at h; simpa [Function.comp_def] using h.symm
  map_bEdge v := by
    have h := congr_arg (Option.map φ.toEquiv.symm) (φ.map_bEdge (φ.toEquiv.symm v))
    rw [Equiv.apply_symm_apply, Option.map_map] at h; simpa [Function.comp_def] using h.symm

private lemma conj_mem_of_walk {V : Type*} {Γ : PSLGraph V} {r₁ v₁ : V} (h₁ : Γ.IsReduced r₁)
    {p : List Letter} (hp : Γ.walk r₁ p = some v₁) {x : PSL(2, ℤ)}
    (hx : Γ.walk v₁ (geodesicEquiv x).1 = some v₁) :
    evalWord p * x * (evalWord p)⁻¹ ∈ acceptedSubgroup Γ r₁ h₁ := by
  have h := evalWord_mem_acceptedSubgroup_of_walk Γ r₁ h₁ (w := p ++ (geodesicEquiv x).1 ++
    invWord p) (by rw [PSLGraph.walk_append, PSLGraph.walk_append, hp, Option.bind_some, hx,
      Option.bind_some, Γ.walk_invWord hp])
  rwa [evalWord_append, evalWord_append, evalWord_geodesicEquiv x, evalWord_invWord] at h

/-- Proposition 2.4 (conjugacy characterization): two `PSL`-cyclically reduced finitely generated
subgroups of `PSL(2, ℤ)` are conjugate iff their underlying (unrooted) Stallings graphs are
isomorphic. -/
theorem conj_iff_stallings_iso {H₁ H₂ : Subgroup PSL(2, ℤ)} (hfg₁ : Group.FG H₁)
    (h₁ : (stallingsGraph H₁).IsCyclicallyReduced)
    (h₂ : (stallingsGraph H₂).IsCyclicallyReduced) :
    (∃ g : PSL(2, ℤ), H₂ = Subgroup.map (MulAut.conj g).toMonoidHom H₁) ↔
      Nonempty ((stallingsGraph H₁).Iso (stallingsGraph H₂)) := by
  classical
  constructor
  · rintro ⟨g, rfl⟩
    let H₂ := Subgroup.map (MulAut.conj g).toMonoidHom H₁
    have hfg₂ : Group.FG H₂ := by
      rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff] at hfg₁ ⊢
      rcases hfg₁ with ⟨S, hcl, hS⟩
      exact ⟨(MulAut.conj g).toMonoidHom '' S, by rw [← MonoidHom.map_closure, hcl], hS.image _⟩
    have : Finite (StallingsVert H₁) := (stallingsGraph_finite_iff_fg H₁).mpr hfg₁
    have : Finite (StallingsVert H₂) := (stallingsGraph_finite_iff_fg H₂).mpr hfg₂
    let w₀ := (geodesicEquiv g⁻¹).1
    have hw₀_geod : IsGeodesic w₀ := (geodesicEquiv g⁻¹).2
    have hw₀_eval : evalWord w₀ = g⁻¹ := evalWord_geodesicEquiv g⁻¹
    obtain ⟨v₁, hv₁⟩ : ∃ v₁ : StallingsVert H₁,
        (stallingsGraph H₁).walk (stallingsRoot H₁) w₀ = some v₁ := by
      cases hrev : w₀.reverse with
      | nil =>
        exact ⟨stallingsRoot H₁, by rw [List.reverse_eq_nil_iff.mp hrev, PSLGraph.walk_nil]⟩
      | cons c r =>
        have hw₀_snoc : w₀ = r.reverse ++ [c] := by simpa using congr_arg List.reverse hrev
        obtain ⟨u, hu_geod, hu_walk, hu_ne, hu_head⟩ :=
          exists_geodCycle_of_cr (stallingsGraph H₂) (stallingsRoot H₂)
            (stallingsGraph_isReduced H₂) h₂ (!c.isA)
        have hu_mem : evalWord u ∈ H₂ := by
          rw [← acceptedSubgroup_stallingsGraph H₂]
          exact evalWord_mem_acceptedSubgroup_of_walk _ _ _ hu_walk
        obtain ⟨l, hl⟩ : ∃ l, l ∈ u.getLast? := by
          cases hru : u.reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hru) hu_ne
          | cons l r' =>
            have hu' : u = r'.reverse ++ [l] := by simpa using congr_arg List.reverse hru
            exact ⟨l, by rw [hu', List.getLast?_append_of_ne_nil _ (List.cons_ne_nil l []),
              List.getLast?_singleton]; rfl⟩
        by_cases hlc : l.isA = !c.isA
        · have hgeod : IsGeodesic (w₀ ++ u ++ invWord w₀) := by
            rw [isGeodesic_def, List.isChain_append, List.isChain_append]
            refine ⟨⟨(isGeodesic_def _).mp hw₀_geod, (isGeodesic_def _).mp hu_geod,
              fun x hx y hy ↦ ?_⟩, (isGeodesic_def _).mp hw₀_geod.invWord, fun x hx y hy ↦ ?_⟩
            · rw [hw₀_snoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c []),
                List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
              rw [← hx, hu_head y hy]; cases c.isA <;> simp
            · rw [List.getLast?_append_of_ne_nil _ hu_ne] at hx
              rw [Option.some.inj (hx.symm.trans hl), hlc]
              rw [hw₀_snoc, invWord_append, invWord_cons, invWord_nil, List.nil_append,
                List.singleton_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
              rw [← hy, Letter.isA_inv]; cases c.isA <;> simp
          have hmem1 : evalWord (w₀ ++ u ++ invWord w₀) ∈ H₁ := by
            rw [evalWord_append, evalWord_append, evalWord_invWord, hw₀_eval, inv_inv]
            rcases hu_mem with ⟨x, hx, hgx⟩; change g * x * g⁻¹ = evalWord u at hgx
            rwa [show g⁻¹ * evalWord u * g = x by rw [← hgx]; group]
          have hw1 := (mem_iff_walk_stallingsGraph H₁ _).mp hmem1
          rw [geodesicEquiv_evalWord _ hgeod, PSLGraph.walk_append, PSLGraph.walk_append] at hw1
          rcases Option.bind_eq_some_iff.mp hw1 with ⟨x, hx, _⟩
          rcases Option.bind_eq_some_iff.mp hx with ⟨v₁, hv₁, _⟩; exact ⟨v₁, hv₁⟩
        · have hlc' : l.isA = c.isA := by cases h1 : l.isA <;> cases h2 : c.isA <;> simp_all
          have hcyc : ∀ x ∈ u.getLast?, ∀ y ∈ u.head?, x.isA ≠ y.isA := fun x hx y hy ↦ by
            rw [Option.some.inj (hx.symm.trans hl), hlc', hu_head y hy]; cases c.isA <;> simp
          have hU := geod_replicate hu_geod hu_ne hcyc (w₀.length + 1) (by omega)
          let U := (List.replicate (w₀.length + 1) u).flatten
          have hU_mem : evalWord U ∈ H₂ := by
            have : ∀ k, evalWord (List.replicate k u).flatten ∈ H₂ := fun k ↦ by
              induction k with
              | zero => simp [H₂.one_mem]
              | succ k ih => rw [List.replicate_succ, List.flatten_cons, evalWord_append]
                             exact H₂.mul_mem hu_mem ih
            exact this _
          have hU_len : (invWord w₀).length < U.length := by
            rw [invWord_length, hU.2.1]
            have := Nat.le_mul_of_pos_right (w₀.length + 1) (List.length_pos_of_ne_nil hu_ne)
            omega
          rcases exists_prefix_geod_mul (invWord w₀) U hU.1 hw₀_geod.invWord hU_len with
            ⟨Q, hQ_geod, hQ_ev, _, hQ_head⟩
          have hgeod : IsGeodesic (w₀ ++ Q) := by
            rw [isGeodesic_def, List.isChain_append]
            refine ⟨(isGeodesic_def _).mp hw₀_geod, (isGeodesic_def _).mp hQ_geod,
              fun x hx y hy ↦ ?_⟩
            rw [hw₀_snoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c []),
              List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
            rw [← hx, hu_head y (hU.2.2 ▸ hQ_head ▸ hy)]; cases c.isA <;> simp
          have hmem1 : evalWord (w₀ ++ Q) ∈ H₁ := by
            rw [evalWord_append, hQ_ev, evalWord_invWord, hw₀_eval, inv_inv]
            rcases hU_mem with ⟨x, hx, hgx⟩; change g * x * g⁻¹ = evalWord U at hgx
            rwa [show g⁻¹ * (evalWord U * g) = x by rw [← hgx]; group]
          have hw1 := (mem_iff_walk_stallingsGraph H₁ _).mp hmem1
          rw [geodesicEquiv_evalWord _ hgeod, PSLGraph.walk_append] at hw1
          rcases Option.bind_eq_some_iff.mp hw1 with ⟨v₁, hv₁, _⟩; exact ⟨v₁, hv₁⟩
    have hred1 : (stallingsGraph H₁).IsReduced v₁ := h₁.isReduced v₁
    have hacc : acceptedSubgroup (stallingsGraph H₁) v₁ hred1 = H₂ := by
      ext y; constructor
      · intro hy
        have hx := conj_mem_of_walk (stallingsGraph_isReduced H₁) hv₁
          ((mem_acceptedSubgroup_iff _ v₁ hred1 y).mp hy)
        rw [acceptedSubgroup_stallingsGraph H₁, hw₀_eval, inv_inv] at hx
        exact ⟨g⁻¹ * y * g, hx, by change g * (g⁻¹ * y * g) * g⁻¹ = y; group⟩
      · rintro ⟨x, hx, rfl⟩
        have hmem := conj_mem_of_walk hred1 ((stallingsGraph H₁).walk_invWord hv₁)
          ((mem_iff_walk_stallingsGraph H₁ x).mp hx)
        rwa [evalWord_invWord, hw₀_eval, inv_inv] at hmem
    have φ := stallingsGraph_acceptedSubgroup (stallingsGraph H₁) v₁ hred1
    rw [hacc] at φ; exact ⟨isoSymm φ.toIso⟩
  · rintro ⟨φ⟩
    obtain ⟨w, hw⟩ : ∃ w : List Letter,
        (stallingsGraph H₂).walk (stallingsRoot H₂) w = some (φ.toEquiv (stallingsRoot H₁)) := by
      have hconn2 := ((PSLGraph.isConnected_iff _).mp
        ((PSLGraph.isReduced_iff _ _).mp (stallingsGraph_isReduced H₂)).1).2
        (stallingsRoot H₂) (φ.toEquiv (stallingsRoot H₁))
      generalize φ.toEquiv (stallingsRoot H₁) = target at hconn2
      induction hconn2 with
      | refl => exact ⟨[], PSLGraph.walk_nil _ _⟩
      | @tail x y _ hxy ih =>
        rcases ih with ⟨w, hw⟩; rw [PSLGraph.adj_def] at hxy
        have hsnoc : ∀ {l : Letter}, (stallingsGraph H₂).step x l = some y →
            (stallingsGraph H₂).walk (stallingsRoot H₂) (w ++ [l]) = some y := fun hs ↦ by
          rw [PSLGraph.walk_append, hw, Option.bind_some, PSLGraph.walk_cons, hs,
            Option.bind_some, PSLGraph.walk_nil]
        rcases hxy with h | h | h
        · exact ⟨w ++ [.a], hsnoc (by rwa [PSLGraph.step_a])⟩
        · exact ⟨w ++ [.b], hsnoc (by rwa [PSLGraph.step_b])⟩
        · exact ⟨w ++ [.bInv], hsnoc (((stallingsGraph H₂).step_bInv_eq_some_iff x y).mpr h)⟩
    refine ⟨evalWord w, ?_⟩
    ext y; constructor
    · intro hy
      have hcyc2 : (stallingsGraph H₂).walk (φ.toEquiv (stallingsRoot H₁))
          (invWord w ++ (geodesicEquiv y).1 ++ w) = some (φ.toEquiv (stallingsRoot H₁)) := by
        rw [PSLGraph.walk_append, PSLGraph.walk_append, (stallingsGraph H₂).walk_invWord hw,
          Option.bind_some, (mem_iff_walk_stallingsGraph H₂ y).mp hy, Option.bind_some, hw]
      have hcyc1 : (stallingsGraph H₁).walk (stallingsRoot H₁)
          (invWord w ++ (geodesicEquiv y).1 ++ w) = some (stallingsRoot H₁) := by
        rw [iso_walk φ] at hcyc2
        rcases Option.map_eq_some_iff.mp hcyc2 with ⟨z, hz, hze⟩
        rwa [φ.toEquiv.injective hze] at hz
      have hx : evalWord (invWord w ++ (geodesicEquiv y).1 ++ w) ∈ H₁ := by
        rw [← acceptedSubgroup_stallingsGraph H₁]
        exact evalWord_mem_acceptedSubgroup_of_walk _ _ _ hcyc1
      rw [evalWord_append, evalWord_append, evalWord_invWord, evalWord_geodesicEquiv y] at hx
      exact ⟨(evalWord w)⁻¹ * y * evalWord w, hx, by
        change evalWord w * ((evalWord w)⁻¹ * y * evalWord w) * (evalWord w)⁻¹ = y; group⟩
    · rintro ⟨x, hx, rfl⟩
      have hmem := conj_mem_of_walk (stallingsGraph_isReduced H₂) hw (by
        rw [iso_walk φ, (mem_iff_walk_stallingsGraph H₁ x).mp hx, Option.map_some])
      rwa [acceptedSubgroup_stallingsGraph H₂] at hmem

/-- Conjugation action form of `conj_iff_stallings_iso` using `ConjAct PSL(2, ℤ)`. -/
theorem conjAct_iff_stallings_iso {H₁ H₂ : Subgroup PSL(2, ℤ)} (hfg₁ : Group.FG H₁)
    (h₁ : (stallingsGraph H₁).IsCyclicallyReduced)
    (h₂ : (stallingsGraph H₂).IsCyclicallyReduced) :
    (∃ g : ConjAct PSL(2, ℤ), g • H₁ = H₂) ↔
      Nonempty ((stallingsGraph H₁).Iso (stallingsGraph H₂)) := by
  rw [← conj_iff_stallings_iso hfg₁ h₁ h₂]
  constructor
  · rintro ⟨g, rfl⟩; refine ⟨ConjAct.ofConjAct g, ?_⟩; ext x
    simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
      ConjAct.ofConjAct_inv, inv_inv, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    exact ⟨fun hx ↦ ⟨(ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g, hx, by group⟩,
      fun ⟨y, hy, h⟩ ↦ by simpa [← h, mul_assoc] using hy⟩
  · rintro ⟨g, rfl⟩; refine ⟨ConjAct.toConjAct g, ?_⟩; ext x
    simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
      ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv, Subgroup.mem_map,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun hx ↦ ⟨g⁻¹ * x * g, hx, by group⟩,
      fun ⟨y, hy, h⟩ ↦ by simpa [← h, mul_assoc] using hy⟩

end

end Papers.arxiv_2310_18923
