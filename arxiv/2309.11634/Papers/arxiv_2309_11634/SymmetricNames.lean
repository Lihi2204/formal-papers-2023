module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, "Conway and Doyle Can Divide
   by Three, But I Can't", arXiv:2309.11634, https://arxiv.org/abs/2309.11634, DOI:
   https://doi.org/10.1007/s00283-023-10296-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11634.SymmetricPoset
public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelRecursion

/-!
# Definability of Symmetric Names in Transitive ZF Models

First-order definability (`ZFClass.StDef`) and `ZF`-model closure for Cohen's $n$-socks symmetry
group (`GPerm n`), finite supports (`suppSet n`), condition actions (`actCond`), name actions
(`actName`), and hereditarily symmetric names (`IsHS n`) for `arXiv:2309.11634`.

## Source correspondence
- `conway_dividing.tex`: §2 `thm-sock_division` (lines 111–114)
  symmetric submodel definability infrastructure.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_11634

open ZFClass (StDef pair_left_mem pair_right_mem)

private lemma rank_wf : WellFounded (InvImage (· < ·) (ZFSet.rank : ZFSet.{0} → Ordinal.{0})) :=
  InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{0}))

private lemma rank_lt_tc {u z : ZFSet.{0}} (hu : u ∈ z.transitiveClosure) :
    InvImage (· < ·) ZFSet.rank u z := by
  change u.rank < z.rank; rw [← ZFSet.rank_transitiveClosure z]; exact ZFSet.rank_lt_of_mem hu

private lemma not_mem_tc (z : ZFSet.{0}) : z ∉ z.transitiveClosure := fun h ↦
  (lt_irrefl z.rank) (by simpa [ZFSet.rank_transitiveClosure] using ZFSet.rank_lt_of_mem h)

private lemma insert_tc_isTransitive (z : ZFSet.{0}) :
    (insert z z.transitiveClosure).IsTransitive := fun y hy v hv ↦ by
  rcases ZFSet.mem_insert_iff.mp hy with rfl | hytc
  exacts [ZFSet.mem_insert_of_mem _ (ZFSet.mem_transitiveClosure_of_mem hv),
    ZFSet.mem_insert_of_mem _ ((ZFSet.isTransitive_transitiveClosure z).mem_trans hv hytc)]

private lemma mem_vOmega_of_finite {y : ZFSet.{0}} (hfin : (y : Set ZFSet.{0}).Finite)
    (hy : ∀ z ∈ y, z ∈ vOmega) : y ∈ vOmega := by
  classical
  let rk (z : ZFSet.{0}) : ℕ :=
    if h : z ∈ y then (Ordinal.lt_omega0.mp (mem_vOmega_iff.mp (hy z h))).choose + 1 else 0
  let m := hfin.toFinset.sup rk
  rw [vOmega_def]
  refine ZFSet.vonNeumann_subset_of_le (Ordinal.natCast_lt_omega0 (m + 1)).le ?_
  rw [Nat.cast_add, Nat.cast_one, ZFSet.vonNeumann_add_one, ZFSet.mem_powerset]
  intro z hz; rw [ZFSet.mem_vonNeumann]
  have hlt : z.rank < (rk z : Ordinal.{0}) := by
    let c := (Ordinal.lt_omega0.mp (mem_vOmega_iff.mp (hy z hz))).choose
    have hc : (c : Ordinal.{0}) = z.rank :=
      (Ordinal.lt_omega0.mp (mem_vOmega_iff.mp (hy z hz))).choose_spec.symm
    have hrk : rk z = c + 1 := by simp only [rk, hz, ↓reduceDIte]; rfl
    rw [hrk, ← hc]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self c)
  exact hlt.trans_le (Nat.cast_le.mpr (Finset.le_sup (f := rk) (hfin.mem_toFinset.mpr hz)))

private lemma pair_mem_vOmega_inv {a b : ZFSet.{0}} (h : ZFSet.pair a b ∈ vOmega) :
    a ∈ vOmega ∧ b ∈ vOmega :=
  ⟨mem_vOmega_iff.mpr ((ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.mpr rfl)).trans <|
    (ZFSet.rank_lt_of_mem (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _)).trans
      (mem_vOmega_iff.mp h)),
   mem_vOmega_iff.mpr ((ZFSet.rank_lt_of_mem
     (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))).trans <|
    (ZFSet.rank_lt_of_mem (by
      rw [ZFSet.pair]; exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))).trans
      (mem_vOmega_iff.mp h))⟩

private lemma pair_left_mem_tr {T u σ p : ZFSet.{0}} (hT : T.IsTransitive) (hu : u ∈ T)
    (hp : ZFSet.pair σ p ∈ u) : σ ∈ T :=
  hT.mem_trans (ZFSet.mem_singleton.mpr rfl)
    (hT.mem_trans (ZFSet.mem_insert _ _) (hT.mem_trans hp hu))

private lemma pair_left_mem_tc {z σ p : ZFSet.{0}} (hp : ZFSet.pair σ p ∈ z) :
    σ ∈ z.transitiveClosure :=
  (ZFSet.isTransitive_transitiveClosure z).mem_trans (ZFSet.mem_singleton.mpr rfl)
    ((ZFSet.isTransitive_transitiveClosure z).mem_trans (ZFSet.mem_insert _ _)
      (ZFSet.mem_transitiveClosure_of_mem hp))

private lemma triplePair_mem_M {M : ZFClass.{0}} (hM : M.IsTransitiveClass) {s : ZFSet.{0}}
    (hs : s ∈ M) {i k k' : ZFSet.{0}} (h : ZFSet.pair i (ZFSet.pair k k') ∈ s) :
    i ∈ M ∧ k ∈ M ∧ k' ∈ M :=
  have hp := pair_right_mem hM (hM.mem_of_mem hs h)
  ⟨pair_left_mem hM (hM.mem_of_mem hs h), pair_left_mem hM hp, pair_right_mem hM hp⟩

private lemma stDef_isPair {M : ZFClass.{0}} (hM : M.IsTransitiveClass) {m : ℕ}
    (z a b : Fin m) : M.StDef m (fun xs ↦ (xs z).1 = ZFSet.pair (xs a).1 (xs b).1) :=
  (ZFClass.isDef_isPair hM).relabel ![a, b, z]

private lemma stDef_pairMem {M : ZFClass.{0}} (hM : M.IsTransitiveClass) {m : ℕ}
    (a b s : Fin m) : M.StDef m (fun xs ↦ ZFSet.pair (xs a).1 (xs b).1 ∈ (xs s).1) :=
  (ZFClass.isDef_pairMem hM).relabel ![a, b, s]

private lemma stDef_triplePairMem {M : ZFClass.{0}} (hM : M.IsTransitiveClass) {m : ℕ}
    (a b c s : Fin m) :
    M.StDef m (fun xs ↦ ZFSet.pair (xs a).1 (ZFSet.pair (xs b).1 (xs c).1) ∈ (xs s).1) :=
  StDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    exact ⟨fun h ↦ ⟨⟨_, pair_right_mem hM (hM.mem_of_mem (xs s).2 h)⟩, rfl, h⟩,
      fun ⟨_, hp, h⟩ ↦ hp ▸ h⟩) <|
  StDef.ex ((stDef_isPair hM 0 b.succ c.succ).and (stDef_pairMem hM a.succ 0 s.succ))

private lemma stDef_isTriplePair {M : ZFClass.{0}} (hM : M.IsTransitiveClass) {m : ℕ}
    (z a b c : Fin m) :
    M.StDef m (fun xs ↦ (xs z).1 = ZFSet.pair (xs a).1 (ZFSet.pair (xs b).1 (xs c).1)) :=
  StDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    exact ⟨fun h ↦ ⟨⟨_, pair_right_mem hM (h ▸ (xs z).2)⟩, rfl, h⟩,
      fun ⟨_, hp, h⟩ ↦ h.trans (by rw [hp])⟩) <|
  StDef.ex ((stDef_isPair hM 0 b.succ c.succ).and (stDef_isPair hM z.succ a.succ 0))

private lemma stDef_sockIdx3Eq {M : ZFClass.{0}} (hM : M.IsTransitiveClass) {m : ℕ}
    (u i k r : Fin m) :
    M.StDef m (fun xs ↦ (xs u).1 = ZFSet.pair (ZFSet.pair (xs i).1 (xs k).1) (xs r).1) :=
  StDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    exact ⟨fun h ↦ ⟨⟨_, pair_left_mem hM (h ▸ (xs u).2)⟩, rfl, h⟩,
      fun ⟨_, hp, h⟩ ↦ h.trans (by rw [hp])⟩) <|
  StDef.ex ((stDef_isPair hM 0 i.succ k.succ).and (stDef_isPair hM u.succ 0 r.succ))

private lemma stDef_tpFun {M : ZFClass.{0}} (hM : M.IsTransitiveClass) {m : ℕ} (i s : Fin m) :
    M.StDef m (fun xs ↦ ∀ a b c : ZFSet.{0}, ZFSet.pair (xs i).1 (ZFSet.pair a b) ∈ (xs s).1 →
      ZFSet.pair (xs i).1 (ZFSet.pair a c) ∈ (xs s).1 → b = c) :=
  StDef.congr (fun xs ↦ ⟨fun h a b c m1 m2 ↦ Subtype.ext (h a.1 b.1 c.1 m1 m2),
    fun h a b c m1 m2 ↦ let t1 := triplePair_mem_M hM (xs s).2 m1
      let t2 := triplePair_mem_M hM (xs s).2 m2
      congrArg Subtype.val (h ⟨a, t1.2.1⟩ ⟨b, t1.2.2⟩ ⟨c, t2.2.2⟩ m1 m2)⟩) <|
  StDef.all (StDef.all (StDef.all
    ((stDef_triplePairMem hM i.succ.succ.succ 2 1 s.succ.succ.succ).imp
      ((stDef_triplePairMem hM i.succ.succ.succ 2 0 s.succ.succ.succ).imp (StDef.of_eq 1 0)))))

private lemma stDef_tpInj {M : ZFClass.{0}} (hM : M.IsTransitiveClass) {m : ℕ} (i s : Fin m) :
    M.StDef m (fun xs ↦ ∀ a b c : ZFSet.{0}, ZFSet.pair (xs i).1 (ZFSet.pair a c) ∈ (xs s).1 →
      ZFSet.pair (xs i).1 (ZFSet.pair b c) ∈ (xs s).1 → a = b) :=
  StDef.congr (fun xs ↦ ⟨fun h a b c m1 m2 ↦ Subtype.ext (h a.1 b.1 c.1 m1 m2),
    fun h a b c m1 m2 ↦ let t1 := triplePair_mem_M hM (xs s).2 m1
      let t2 := triplePair_mem_M hM (xs s).2 m2
      congrArg Subtype.val (h ⟨a, t1.2.1⟩ ⟨b, t2.2.1⟩ ⟨c, t1.2.2⟩ m1 m2)⟩) <|
  StDef.all (StDef.all (StDef.all
    ((stDef_triplePairMem hM i.succ.succ.succ 2 0 s.succ.succ.succ).imp
      ((stDef_triplePairMem hM i.succ.succ.succ 1 0 s.succ.succ.succ).imp (StDef.of_eq 2 1)))))

private lemma stDef_tpDom {M : ZFClass.{0}} (hM : M.IsTransitiveClass) (A : M) :
    M.StDef 2 (fun xs ↦ ∀ a ∈ A.1, ∃ b ∈ A.1, ZFSet.pair (xs 0).1 (ZFSet.pair a b) ∈ (xs 1).1) :=
  StDef.congr (fun _ ↦
    ⟨fun h a ha ↦ let ⟨b, hb, hm⟩ := h a.1 ha; ⟨⟨b, hM.mem_of_mem A.2 hb⟩, hb, hm⟩,
     fun h a ha ↦ let ⟨b, hb, hm⟩ := h ⟨a, hM.mem_of_mem A.2 ha⟩ ha; ⟨b.1, hb, hm⟩⟩) <|
  StDef.all ((StDef.of_mem_const 0 A).imp (StDef.ex ((StDef.of_mem_const 0 A).and
    (stDef_triplePairMem hM 2 1 0 3))))

private lemma stDef_tpRan {M : ZFClass.{0}} (hM : M.IsTransitiveClass) (A : M) :
    M.StDef 2 (fun xs ↦ ∀ b ∈ A.1, ∃ a ∈ A.1, ZFSet.pair (xs 0).1 (ZFSet.pair a b) ∈ (xs 1).1) :=
  StDef.congr (fun _ ↦
    ⟨fun h b hb ↦ let ⟨a, ha, hm⟩ := h b.1 hb; ⟨⟨a, hM.mem_of_mem A.2 ha⟩, ha, hm⟩,
     fun h b hb ↦ let ⟨a, ha, hm⟩ := h ⟨b, hM.mem_of_mem A.2 hb⟩ hb; ⟨a.1, ha, hm⟩⟩) <|
  StDef.all ((StDef.of_mem_const 0 A).imp (StDef.ex ((StDef.of_mem_const 0 A).and
    (stDef_triplePairMem hM 2 0 1 3))))

/-! ### 1. ZF Encoding of `GPerm n` and Finite Supports (`vOmega`) -/

private noncomputable def gPermRhoZF (n : ℕ) (g : GPerm n) : ZFSet.{0} :=
  ZFSet.iUnion fun t : { p : ℕ × Fin n // g.ρ p.1 ≠ 1 } ↦
    {ZFSet.pair (natZF t.1.1) (ZFSet.pair (natZF t.1.2.1) (natZF (g.ρ t.1.1 t.1.2).1))}

private noncomputable def gPermSigmaZF (n : ℕ) (g : GPerm n) : ZFSet.{0} :=
  ZFSet.iUnion fun t : { p : ℕ × ℕ // g.σ p.1 p.2 ≠ p.2 } ↦
    {ZFSet.pair (natZF t.1.1) (ZFSet.pair (natZF t.1.2) (natZF (g.σ t.1.1 t.1.2)))}

private lemma mem_gPermRhoZF_iff {n : ℕ} {g : GPerm n} {z : ZFSet.{0}} :
    z ∈ gPermRhoZF n g ↔ ∃ (i : ℕ) (k : Fin n), g.ρ i ≠ 1 ∧
      z = ZFSet.pair (natZF i) (ZFSet.pair (natZF k.1) (natZF (g.ρ i k).1)) := by
  rw [gPermRhoZF, ZFSet.mem_iUnion]
  exact ⟨fun ⟨⟨⟨i, k⟩, hi⟩, h⟩ ↦ ⟨i, k, hi, ZFSet.mem_singleton.mp h⟩,
    fun ⟨i, k, hi, h⟩ ↦ ⟨⟨(i, k), hi⟩, ZFSet.mem_singleton.mpr h⟩⟩

private lemma mem_gPermSigmaZF_iff {n : ℕ} {g : GPerm n} {z : ZFSet.{0}} :
    z ∈ gPermSigmaZF n g ↔ ∃ i r : ℕ, g.σ i r ≠ r ∧
      z = ZFSet.pair (natZF i) (ZFSet.pair (natZF r) (natZF (g.σ i r))) := by
  rw [gPermSigmaZF, ZFSet.mem_iUnion]
  exact ⟨fun ⟨⟨⟨i, r⟩, hr⟩, h⟩ ↦ ⟨i, r, hr, ZFSet.mem_singleton.mp h⟩,
    fun ⟨i, r, hr, h⟩ ↦ ⟨⟨(i, r), hr⟩, ZFSet.mem_singleton.mpr h⟩⟩

/-- Canonical `vOmega` encoding of `g : GPerm n` as `ZFSet.pair ρSet σSet`. -/
noncomputable def gPermToZF (n : ℕ) (g : GPerm n) : ZFSet.{0} :=
  ZFSet.pair (gPermRhoZF n g) (gPermSigmaZF n g)

private lemma gPermToZF_eq_pair (n : ℕ) (g : GPerm n) :
    gPermToZF n g = ZFSet.pair (gPermRhoZF n g) (gPermSigmaZF n g) := by rfl

theorem gPermToZF_mem_vOmega (n : ℕ) (g : GPerm n) : gPermToZF n g ∈ vOmega := by
  have hSρ : ({ p : ℕ × Fin n | g.ρ p.1 ≠ 1 }).Finite :=
    (g.ρ_supp.prod (Set.toFinite Set.univ)).subset fun p hp ↦ ⟨hp, trivial⟩
  have hSσ : ({ p : ℕ × ℕ | g.σ p.1 p.2 ≠ p.2 }).Finite :=
    (g.σ_supp_fst.biUnion fun i _ ↦ (g.σ_supp_snd i).image (i, ·)).subset
      fun ⟨i, r⟩ hr ↦ Set.mem_biUnion (fun h1 ↦ hr (by simp [h1])) ⟨r, hr, rfl⟩
  refine gPermToZF_eq_pair n g ▸ pair_mem_vOmega
    (mem_vOmega_of_finite ((hSρ.image fun p : ℕ × Fin n ↦ ZFSet.pair (natZF p.1)
      (ZFSet.pair (natZF p.2.1) (natZF (g.ρ p.1 p.2).1))).subset fun z hz ↦ by
        obtain ⟨i, k, hi, rfl⟩ := mem_gPermRhoZF_iff.mp hz; exact ⟨(i, k), hi, rfl⟩)
      fun z hz ↦ by
        obtain ⟨i, k, _, rfl⟩ := mem_gPermRhoZF_iff.mp hz
        exact pair_mem_vOmega (natZF_mem_vOmega i)
          (pair_mem_vOmega (natZF_mem_vOmega k.1) (natZF_mem_vOmega (g.ρ i k).1)))
    (mem_vOmega_of_finite ((hSσ.image fun p : ℕ × ℕ ↦ ZFSet.pair (natZF p.1)
      (ZFSet.pair (natZF p.2) (natZF (g.σ p.1 p.2)))).subset fun z hz ↦ by
        obtain ⟨i, r, hr, rfl⟩ := mem_gPermSigmaZF_iff.mp hz; exact ⟨(i, r), hr, rfl⟩)
      fun z hz ↦ by
        obtain ⟨i, r, _, rfl⟩ := mem_gPermSigmaZF_iff.mp hz
        exact pair_mem_vOmega (natZF_mem_vOmega i)
          (pair_mem_vOmega (natZF_mem_vOmega r) (natZF_mem_vOmega (g.σ i r))))

/-- First-order predicate characterizing valid `vOmega` encodings of `GPerm n`. -/
def IsGPermZF (n : ℕ) (gZF : ZFSet.{0}) : Prop :=
  gZF ∈ vOmega ∧ ∃ ρSet σSet : ZFSet.{0}, gZF = ZFSet.pair ρSet σSet ∧
    ((∀ z ∈ ρSet, ∃ i k k' : ZFSet.{0},
      i ∈ ZFSet.omega.{0} ∧ k ∈ natZF n ∧ k' ∈ natZF n ∧ z = ZFSet.pair i (ZFSet.pair k k')) ∧
    (∀ i k k' : ZFSet.{0}, ZFSet.pair i (ZFSet.pair k k') ∈ ρSet →
      (∀ k₀ ∈ natZF n, ∃ k₁ ∈ natZF n, ZFSet.pair i (ZFSet.pair k₀ k₁) ∈ ρSet) ∧
      (∀ k₀ k₁ k₂ : ZFSet.{0}, ZFSet.pair i (ZFSet.pair k₀ k₁) ∈ ρSet →
        ZFSet.pair i (ZFSet.pair k₀ k₂) ∈ ρSet → k₁ = k₂) ∧
      (∀ k₁ k₂ k₀ : ZFSet.{0}, ZFSet.pair i (ZFSet.pair k₁ k₀) ∈ ρSet →
        ZFSet.pair i (ZFSet.pair k₂ k₀) ∈ ρSet → k₁ = k₂) ∧
      (∀ k₁ ∈ natZF n, ∃ k₀ ∈ natZF n, ZFSet.pair i (ZFSet.pair k₀ k₁) ∈ ρSet) ∧
      (∃ a b : ZFSet.{0}, ZFSet.pair i (ZFSet.pair a b) ∈ ρSet ∧ a ≠ b))) ∧
    ((∀ z ∈ σSet, ∃ i r r' : ZFSet.{0},
      i ∈ ZFSet.omega.{0} ∧ r ∈ ZFSet.omega.{0} ∧ r' ∈ ZFSet.omega.{0} ∧
      r ≠ r' ∧ z = ZFSet.pair i (ZFSet.pair r r')) ∧
    (∀ i r₁ r₂ r' : ZFSet.{0}, ZFSet.pair i (ZFSet.pair r₁ r') ∈ σSet →
      ZFSet.pair i (ZFSet.pair r₂ r') ∈ σSet → r₁ = r₂) ∧
    (∀ i r r₁ r₂ : ZFSet.{0}, ZFSet.pair i (ZFSet.pair r r₁) ∈ σSet →
      ZFSet.pair i (ZFSet.pair r r₂) ∈ σSet → r₁ = r₂) ∧
    (∀ i r r' : ZFSet.{0}, ZFSet.pair i (ZFSet.pair r r') ∈ σSet →
      (∃ r₀ : ZFSet.{0}, ZFSet.pair i (ZFSet.pair r₀ r) ∈ σSet) ∧
      (∃ r₁ : ZFSet.{0}, ZFSet.pair i (ZFSet.pair r' r₁) ∈ σSet)))

private lemma rho_decode_pair {n : ℕ} {g : GPerm n} {i a b : ZFSet.{0}}
    (h : ZFSet.pair i (ZFSet.pair a b) ∈ gPermRhoZF n g) :
    ∃ (i₀ : ℕ) (k₀ : Fin n), g.ρ i₀ ≠ 1 ∧ i = natZF i₀ ∧ a = natZF k₀.1 ∧
      b = natZF (g.ρ i₀ k₀).1 := by
  obtain ⟨i₀, k₀, hi₀, e⟩ := mem_gPermRhoZF_iff.mp h
  obtain ⟨ei, ep⟩ := ZFSet.pair_injective e; obtain ⟨ea, eb⟩ := ZFSet.pair_injective ep
  exact ⟨i₀, k₀, hi₀, ei, ea, eb⟩

private lemma sigma_decode_pair {n : ℕ} {g : GPerm n} {i a b : ZFSet.{0}}
    (h : ZFSet.pair i (ZFSet.pair a b) ∈ gPermSigmaZF n g) :
    ∃ i₀ r₀ : ℕ, g.σ i₀ r₀ ≠ r₀ ∧ i = natZF i₀ ∧ a = natZF r₀ ∧ b = natZF (g.σ i₀ r₀) := by
  obtain ⟨i₀, r₀, hr₀, e⟩ := mem_gPermSigmaZF_iff.mp h
  obtain ⟨ei, ep⟩ := ZFSet.pair_injective e; obtain ⟨ea, eb⟩ := ZFSet.pair_injective ep
  exact ⟨i₀, r₀, hr₀, ei, ea, eb⟩

theorem isGPermZF_gPermToZF (n : ℕ) (g : GPerm n) : IsGPermZF n (gPermToZF n g) := by
  refine ⟨gPermToZF_mem_vOmega n g, gPermRhoZF n g, gPermSigmaZF n g, gPermToZF_eq_pair n g,
    ⟨fun z hz ↦ ?_, fun i k k' hm ↦ ?_⟩, ⟨fun z hz ↦ ?_, fun i r₁ r₂ r' h1 h2 ↦ ?_,
      fun i r r₁ r₂ h1 h2 ↦ ?_, fun i r r' hm ↦ ?_⟩⟩
  · obtain ⟨i, k, _, rfl⟩ := mem_gPermRhoZF_iff.mp hz
    exact ⟨natZF i, natZF k.1, natZF (g.ρ i k).1, natZF_mem_omega i,
      natZF_mem_iff.mpr k.2, natZF_mem_iff.mpr (g.ρ i k).2, rfl⟩
  · obtain ⟨i₀, _, hi₀, rfl, _, _⟩ := rho_decode_pair hm
    refine ⟨fun k₀ hk₀ ↦ ?_, fun k₀ k₁ k₂ h1 h2 ↦ ?_, fun k₁ k₂ k₀ h1 h2 ↦ ?_,
      fun k₁ hk₁ ↦ ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := mem_natZF_iff_exists_fin.mp hk₀
      exact ⟨natZF (g.ρ i₀ j).1, natZF_mem_iff.mpr (g.ρ i₀ j).2,
        mem_gPermRhoZF_iff.mpr ⟨i₀, j, hi₀, rfl⟩⟩
    · obtain ⟨_, j₁, _, ei1, ek1, e1'⟩ := rho_decode_pair h1
      obtain ⟨_, j₂, _, ei2, ek2, e2'⟩ := rho_decode_pair h2
      obtain rfl := natZF_injective (ei1.symm.trans ei2)
      rw [e1', e2', Fin.ext (natZF_injective (ek1.symm.trans ek2))]
    · obtain ⟨_, j₁, _, ei1, ek1, e1'⟩ := rho_decode_pair h1
      obtain ⟨_, j₂, _, ei2, ek2, e2'⟩ := rho_decode_pair h2
      obtain rfl := natZF_injective (ei1.symm.trans ei2)
      rw [ek1, ek2, (g.ρ _).injective (Fin.ext (natZF_injective (e1'.symm.trans e2')))]
    · obtain ⟨j₁, rfl⟩ := mem_natZF_iff_exists_fin.mp hk₁
      exact ⟨natZF ((g.ρ i₀)⁻¹ j₁).1, natZF_mem_iff.mpr ((g.ρ i₀)⁻¹ j₁).2,
        mem_gPermRhoZF_iff.mpr ⟨i₀, (g.ρ i₀)⁻¹ j₁, hi₀, by simp⟩⟩
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, g.ρ i₀ j ≠ j := by
        by_contra! hall; exact hi₀ (DFunLike.ext _ _ hall)
      exact ⟨natZF j.1, natZF (g.ρ i₀ j).1, mem_gPermRhoZF_iff.mpr ⟨i₀, j, hi₀, rfl⟩,
        fun h ↦ hj (Fin.ext (natZF_injective h.symm))⟩
  · obtain ⟨i, r, hr, rfl⟩ := mem_gPermSigmaZF_iff.mp hz
    exact ⟨natZF i, natZF r, natZF (g.σ i r), natZF_mem_omega i, natZF_mem_omega r,
      natZF_mem_omega (g.σ i r), fun h ↦ hr (natZF_injective h.symm), rfl⟩
  · obtain ⟨i₁, s₁, _, ei1, er1, e1'⟩ := sigma_decode_pair h1
    obtain ⟨i₂, s₂, _, ei2, er2, e2'⟩ := sigma_decode_pair h2
    obtain rfl := natZF_injective (ei1.symm.trans ei2)
    rw [er1, er2, (g.σ i₁).injective (natZF_injective (e1'.symm.trans e2'))]
  · obtain ⟨i₁, s₁, _, ei1, er1, e1'⟩ := sigma_decode_pair h1
    obtain ⟨i₂, s₂, _, ei2, er2, e2'⟩ := sigma_decode_pair h2
    obtain rfl := natZF_injective (ei1.symm.trans ei2)
    obtain rfl : s₁ = s₂ := natZF_injective (er1.symm.trans er2); rw [e1', e2']
  · obtain ⟨i₀, s, hs, rfl, rfl, rfl⟩ := sigma_decode_pair hm
    refine ⟨⟨natZF ((g.σ i₀)⁻¹ s), mem_gPermSigmaZF_iff.mpr ⟨i₀, (g.σ i₀)⁻¹ s, fun h ↦ by
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
        exact hs ((congrArg (g.σ i₀) h).trans (Equiv.apply_symm_apply (g.σ i₀) s)), by simp⟩⟩,
      ⟨natZF (g.σ i₀ (g.σ i₀ s)), mem_gPermSigmaZF_iff.mpr
        ⟨i₀, g.σ i₀ s, fun h ↦ hs ((g.σ i₀).injective h), rfl⟩⟩⟩

theorem gPermToZF_injective (n : ℕ) : Function.Injective (gPermToZF n) := by
  intro g₁ g₂ hEq; rw [gPermToZF_eq_pair, gPermToZF_eq_pair] at hEq
  obtain ⟨hρ, hσ⟩ := ZFSet.pair_injective hEq; ext i k
  · by_cases h1 : g₁.ρ i = 1
    · have h2 : g₂.ρ i = 1 := by
        by_contra hne
        obtain ⟨_, _, hi', ei, _⟩ := rho_decode_pair (hρ ▸ mem_gPermRhoZF_iff.mpr ⟨i, k, hne, rfl⟩)
        exact hi' (natZF_injective ei ▸ h1)
      rw [h1, h2]
    · obtain ⟨_, _, _, ei, ek, ek'⟩ := rho_decode_pair (hρ ▸ mem_gPermRhoZF_iff.mpr ⟨i, k, h1, rfl⟩)
      obtain rfl := natZF_injective ei; obtain rfl := Fin.ext (natZF_injective ek)
      exact natZF_injective ek'
  · by_cases h1 : g₁.σ i k = k
    · by_contra hne
      obtain ⟨_, _, hr', ei, er, _⟩ := sigma_decode_pair
        (hσ ▸ mem_gPermSigmaZF_iff.mpr ⟨i, k, fun h ↦ hne (h1.trans h.symm), rfl⟩)
      obtain rfl := natZF_injective ei; obtain rfl := natZF_injective er; exact hr' h1
    · obtain ⟨_, _, _, ei, er, er'⟩ :=
        sigma_decode_pair (hσ ▸ mem_gPermSigmaZF_iff.mpr ⟨i, k, h1, rfl⟩)
      obtain rfl := natZF_injective ei; obtain rfl := natZF_injective er
      exact natZF_injective er'

private lemma finite_fst_of_vOmega {A : ZFSet.{0}} (hA : A ∈ vOmega) (S : Set ℕ)
    (hS : ∀ i ∈ S, ∃ p : ZFSet.{0}, ZFSet.pair (natZF i) p ∈ A) : S.Finite := by
  classical
  let getI (z : ZFSet.{0}) : ℕ :=
    if h : ∃ i : ℕ, ∃ p : ZFSet.{0}, z = ZFSet.pair (natZF i) p then h.choose else 0
  refine ((finite_of_mem_vOmega hA).image getI).subset fun i hi ↦ ?_
  obtain ⟨p, hp⟩ := hS i hi; refine ⟨ZFSet.pair (natZF i) p, hp, ?_⟩
  dsimp only [getI]; split_ifs with h
  · exact natZF_injective (ZFSet.pair_injective h.choose_spec.choose_spec).1.symm
  · exact (h ⟨i, p, rfl⟩).elim

theorem exists_gPerm_of_isGPermZF {n : ℕ} {gZF : ZFSet.{0}} (hg : IsGPermZF n gZF) :
    ∃ g : GPerm n, gPermToZF n g = gZF := by
  classical
  obtain ⟨hgv, ρSet, σSet, rfl, ⟨hρMem, hρProp⟩, ⟨hσMem, hσInj, hσFun, hσDomRan⟩⟩ := hg
  obtain ⟨hρv, hσv⟩ := pair_mem_vOmega_inv hgv
  have hSigmaDec {i₀ r₀ r₁ : ZFSet.{0}} (hm : ZFSet.pair i₀ (ZFSet.pair r₀ r₁) ∈ σSet) :
      ∃ a b c : ℕ, i₀ = natZF a ∧ r₀ = natZF b ∧ r₁ = natZF c ∧ b ≠ c := by
    obtain ⟨i, r, r', hi, hr, hr', hne, e⟩ := hσMem _ hm
    obtain ⟨a, rfl⟩ := mem_omega_iff_exists_natZF.mp hi
    obtain ⟨b, rfl⟩ := mem_omega_iff_exists_natZF.mp hr
    obtain ⟨c, rfl⟩ := mem_omega_iff_exists_natZF.mp hr'
    obtain ⟨ei, ep⟩ := ZFSet.pair_injective e; obtain ⟨er, er'⟩ := ZFSet.pair_injective ep
    exact ⟨a, b, c, ei, er, er', fun h ↦ hne (congrArg natZF h)⟩
  have hρk {i : ℕ} (hi : ∃ a b : ZFSet.{0}, ZFSet.pair (natZF i) (ZFSet.pair a b) ∈ ρSet)
      (k : Fin n) :
      ∃ k' : Fin n, ZFSet.pair (natZF i) (ZFSet.pair (natZF k.1) (natZF k'.1)) ∈ ρSet := by
    obtain ⟨k₁, hk₁, hm⟩ :=
      (hρProp _ _ _ hi.choose_spec.choose_spec).1 (natZF k.1) (natZF_mem_iff.mpr k.2)
    obtain ⟨j, rfl⟩ := mem_natZF_iff_exists_fin.mp hk₁; exact ⟨j, hm⟩
  let ρFn (i : ℕ) : Equiv.Perm (Fin n) :=
    if h : ∃ a b : ZFSet.{0}, ZFSet.pair (natZF i) (ZFSet.pair a b) ∈ ρSet then
      Equiv.ofBijective (fun k ↦ (hρk h k).choose) <| Finite.injective_iff_bijective.mp
        fun k₁ k₂ he ↦ Fin.ext (natZF_injective ((hρProp _ _ _ h.choose_spec.choose_spec).2.2.1
          _ _ _ (hρk h k₁).choose_spec (he ▸ (hρk h k₂).choose_spec)))
    else 1
  have hρEval {i : ℕ} (h : ∃ a b : ZFSet.{0}, ZFSet.pair (natZF i) (ZFSet.pair a b) ∈ ρSet)
      (k : Fin n) : ZFSet.pair (natZF i) (ZFSet.pair (natZF k.1) (natZF (ρFn i k).1)) ∈ ρSet := by
    dsimp only [ρFn]; split_ifs; exact (hρk h k).choose_spec
  have hρSupp : { i : ℕ | ρFn i ≠ 1 }.Finite := finite_fst_of_vOmega hρv _ fun i hi ↦ by
    have hex : ∃ a b : ZFSet.{0}, ZFSet.pair (natZF i) (ZFSet.pair a b) ∈ ρSet := by
      by_contra hn; apply hi; dsimp only [ρFn]; split_ifs; rfl
    exact ⟨_, hex.choose_spec.choose_spec⟩
  let σDom (i r : ℕ) : Prop :=
    ∃ r' : ℕ, ZFSet.pair (natZF i) (ZFSet.pair (natZF r) (natZF r')) ∈ σSet
  let σRaw (i r : ℕ) : ℕ := if h : σDom i r then h.choose else r
  have hMemOf {i r} (h : σDom i r) :
      ZFSet.pair (natZF i) (ZFSet.pair (natZF r) (natZF (σRaw i r))) ∈ σSet := by
    dsimp only [σRaw]; split_ifs; exact h.choose_spec
  have hEqOf {i r} (h : ¬ σDom i r) : σRaw i r = r := by dsimp only [σRaw]; split_ifs; rfl
  have hDomStep {i a b} (ha : σDom i a) (hEq : σRaw i a = b) : σDom i b := by
    have hm := hMemOf ha; rw [hEq] at hm
    obtain ⟨_, hm'⟩ := (hσDomRan _ _ _ hm).2
    obtain ⟨_, _, s, _, hrr, hrs, _⟩ := hSigmaDec hm'
    obtain rfl := natZF_injective hrr; exact ⟨s, hrs ▸ hm'⟩
  have hσBij (i : ℕ) : Function.Bijective (σRaw i) := ⟨fun r₁ r₂ hEq ↦ by
    by_cases h1 : σDom i r₁ <;> by_cases h2 : σDom i r₂
    · exact natZF_injective (hσInj _ _ _ _ (hMemOf h1) (hEq ▸ hMemOf h2))
    · exact (h2 (hDomStep h1 (hEq.trans (hEqOf h2)))).elim
    · exact (h1 (hDomStep h2 (hEq.symm.trans (hEqOf h1)))).elim
    · rw [← hEqOf h1, ← hEqOf h2, hEq],
  fun r' ↦ by
    by_cases hin : ∃ r₀ : ZFSet.{0}, ZFSet.pair (natZF i) (ZFSet.pair r₀ (natZF r')) ∈ σSet
    · obtain ⟨r₀, hr₀⟩ := hin; obtain ⟨_, r, _, _, hrr₀, _, _⟩ := hSigmaDec hr₀
      have hr₀' : ZFSet.pair (natZF i) (ZFSet.pair (natZF r) (natZF r')) ∈ σSet := hrr₀ ▸ hr₀
      exact ⟨r, natZF_injective (hσFun _ _ _ _ (hMemOf ⟨r', hr₀'⟩) hr₀')⟩
    · exact ⟨r', hEqOf fun ⟨_, hr₁⟩ ↦ hin ⟨_, (hσDomRan _ _ _ hr₁).1.choose_spec⟩⟩⟩
  let σFn (i : ℕ) : Equiv.Perm ℕ := Equiv.ofBijective (σRaw i) (hσBij i)
  have hσSupp1 : { i : ℕ | σFn i ≠ 1 }.Finite := finite_fst_of_vOmega hσv _ fun i hi ↦ by
    obtain ⟨r, hr⟩ : ∃ r, σRaw i r ≠ r := by by_contra! hall; exact hi (DFunLike.ext _ _ hall)
    have hs : σDom i r := by by_contra hnot; exact hr (hEqOf hnot)
    exact ⟨_, hs.choose_spec⟩
  have hσSupp2 (i : ℕ) : { r : ℕ | σFn i r ≠ r }.Finite := by
    let f (r : ℕ) : ZFSet.{0} := ZFSet.pair (natZF i) (ZFSet.pair (natZF r) (natZF (σFn i r)))
    have hfInj : Function.Injective f := fun _ _ h ↦
      natZF_injective (ZFSet.pair_injective (ZFSet.pair_injective h).2).1
    exact ((finite_of_mem_vOmega hσv).preimage hfInj.injOn).subset fun r hr ↦
      hMemOf (by by_contra hn; exact hr (hEqOf hn))
  refine ⟨⟨ρFn, hρSupp, σFn, hσSupp1, hσSupp2⟩, gPermToZF_eq_pair n _ ▸ ?_⟩; congr 1
  · refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨i, k, hi, rfl⟩ := mem_gPermRhoZF_iff.mp hz
      exact hρEval (by by_contra hn; apply hi; dsimp only [ρFn]; split_ifs; rfl) k
    · obtain ⟨i₀, k₀, k₀', hi₀, hk₀, hk₀', rfl⟩ := hρMem z hz
      obtain ⟨i, rfl⟩ := mem_omega_iff_exists_natZF.mp hi₀
      obtain ⟨k, rfl⟩ := mem_natZF_iff_exists_fin.mp hk₀
      obtain ⟨k', rfl⟩ := mem_natZF_iff_exists_fin.mp hk₀'
      have hP := hρProp _ _ _ hz
      have hex : ∃ a b : ZFSet.{0}, ZFSet.pair (natZF i) (ZFSet.pair a b) ∈ ρSet :=
        ⟨natZF k.1, natZF k'.1, hz⟩
      have hkk' : ρFn i k = k' := Fin.ext (natZF_injective (hP.2.1 _ _ _ (hρEval hex k) hz))
      have hne : ρFn i ≠ 1 := by
        obtain ⟨a, b, hab, hne⟩ := hP.2.2.2.2
        obtain ⟨_, ja, jb, _, hja, hjb, he⟩ := hρMem _ hab
        obtain ⟨ea, eb⟩ := ZFSet.pair_injective (ZFSet.pair_injective he).2
        obtain ⟨j₀, rfl⟩ := mem_natZF_iff_exists_fin.mp (ea ▸ hja)
        obtain ⟨j₁, rfl⟩ := mem_natZF_iff_exists_fin.mp (eb ▸ hjb)
        have hj := Fin.ext (natZF_injective (hP.2.1 _ _ _ (hρEval hex j₀) hab))
        intro h1; rw [h1, Equiv.Perm.one_apply] at hj
        exact hne (congrArg (fun k : Fin n ↦ natZF k.1) hj)
      exact mem_gPermRhoZF_iff.mpr ⟨i, k, hne, by rw [hkk']⟩
  · refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨i, r, hr, rfl⟩ := mem_gPermSigmaZF_iff.mp hz
      exact hMemOf (by by_contra hnot; exact hr (hEqOf hnot))
    · obtain ⟨i₀, r₀, r₀', hi₀, hr₀, hr₀', hne, rfl⟩ := hσMem z hz
      obtain ⟨i, rfl⟩ := mem_omega_iff_exists_natZF.mp hi₀
      obtain ⟨r, rfl⟩ := mem_omega_iff_exists_natZF.mp hr₀
      obtain ⟨r', rfl⟩ := mem_omega_iff_exists_natZF.mp hr₀'
      have hEq : σFn i r = r' := natZF_injective (hσFun _ _ _ _ (hMemOf ⟨r', hz⟩) hz)
      exact mem_gPermSigmaZF_iff.mpr
        ⟨i, r, fun h ↦ hne (congrArg natZF (h.symm.trans hEq)), by rw [hEq]⟩

/-- Set of all valid `vOmega` encodings of `GPerm n`. -/
noncomputable def gPermSet (n : ℕ) : ZFSet.{0} := vOmega.sep (IsGPermZF n)
/-- Set of all finite supports (`⊆ idx3Space n`) in `vOmega`. -/
noncomputable def suppSet (n : ℕ) : ZFSet.{0} := vOmega.sep fun E ↦ E ⊆ idx3Space n

theorem gPermSet_def (n : ℕ) : gPermSet n = vOmega.sep (IsGPermZF n) := by rfl
theorem suppSet_def (n : ℕ) : suppSet n = vOmega.sep fun E ↦ E ⊆ idx3Space n := by rfl

@[simp] theorem mem_gPermSet_iff {n : ℕ} {gZF : ZFSet.{0}} :
    gZF ∈ gPermSet n ↔ IsGPermZF n gZF := by
  rw [gPermSet_def, ZFSet.mem_sep]; exact ⟨(·.2), fun h ↦ ⟨h.1, h⟩⟩

@[simp] theorem mem_suppSet_iff {n : ℕ} {E : ZFSet.{0}} :
    E ∈ suppSet n ↔ E ∈ vOmega ∧ E ⊆ idx3Space n := by rw [suppSet_def, ZFSet.mem_sep]

/-- Canonical `ZFSet` encoding of a finite coordinate support `E : Finset (ℕ × Fin n × ℕ)`. -/
noncomputable def suppToZF (n : ℕ) (E : Finset (ℕ × Fin n × ℕ)) : ZFSet.{0} :=
  ZFSet.iUnion fun t : E ↦ {sockIdx3 t.1.1 t.1.2.1 t.1.2.2}

theorem suppToZF_def (n : ℕ) (E : Finset (ℕ × Fin n × ℕ)) :
    suppToZF n E = ZFSet.iUnion fun t : E ↦ {sockIdx3 t.1.1 t.1.2.1 t.1.2.2} := by rfl

@[simp] theorem mem_suppToZF_iff {n : ℕ} {E : Finset (ℕ × Fin n × ℕ)} {u : ZFSet.{0}} :
    u ∈ suppToZF n E ↔ ∃ t ∈ E, u = sockIdx3 t.1 t.2.1 t.2.2 := by
  rw [suppToZF_def, ZFSet.mem_iUnion]
  exact ⟨fun ⟨⟨t, ht⟩, h⟩ ↦ ⟨t, ht, ZFSet.mem_singleton.mp h⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, ZFSet.mem_singleton.mpr h⟩⟩

theorem suppToZF_mem_suppSet (n : ℕ) (E : Finset (ℕ × Fin n × ℕ)) :
    suppToZF n E ∈ suppSet n := by
  refine mem_suppSet_iff.mpr ⟨mem_vOmega_of_finite ((E.finite_toSet.image
      fun t : ℕ × Fin n × ℕ ↦ sockIdx3 t.1 t.2.1 t.2.2).subset fun u hu ↦ ?_) fun u hu ↦ ?_,
    fun u hu ↦ ?_⟩
  · obtain ⟨t, ht, rfl⟩ := mem_suppToZF_iff.mp hu; exact ⟨t, ht, rfl⟩
  · obtain ⟨t, _, rfl⟩ := mem_suppToZF_iff.mp hu; exact sockIdx3_mem_vOmega t.1 t.2.1 t.2.2
  · obtain ⟨t, _, rfl⟩ := mem_suppToZF_iff.mp hu; exact sockIdx3_mem_idx3Space t.1 t.2.1 t.2.2

theorem suppToZF_injective (n : ℕ) : Function.Injective (suppToZF n) := by
  intro E₁ E₂ hEq; ext t
  have hiff := congrArg (sockIdx3 t.1 t.2.1 t.2.2 ∈ ·) hEq
  simp only [mem_suppToZF_iff] at hiff
  exact ⟨fun ht ↦ let ⟨t', ht', he⟩ := hiff.mp ⟨t, ht, rfl⟩
      let ⟨h1, h2, h3⟩ := sockIdx3_injective he; (Prod.ext h1 (Prod.ext h2 h3)) ▸ ht',
    fun ht ↦ let ⟨t', ht', he⟩ := hiff.mpr ⟨t, ht, rfl⟩
      let ⟨h1, h2, h3⟩ := sockIdx3_injective he; (Prod.ext h1 (Prod.ext h2 h3)) ▸ ht'⟩

theorem exists_finset_of_mem_suppSet {n : ℕ} {E : ZFSet.{0}} (hE : E ∈ suppSet n) :
    ∃ EFin : Finset (ℕ × Fin n × ℕ), E = suppToZF n EFin := by
  obtain ⟨hEv, hEsub⟩ := mem_suppSet_iff.mp hE
  let f : ℕ × Fin n × ℕ → ZFSet.{0} := fun t ↦ sockIdx3 t.1 t.2.1 t.2.2
  have hfInj : Function.Injective f := fun _ _ h ↦
    let ⟨h1, h2, h3⟩ := sockIdx3_injective h; Prod.ext h1 (Prod.ext h2 h3)
  have hFin : (f ⁻¹' (E : Set ZFSet.{0})).Finite := (finite_of_mem_vOmega hEv).preimage hfInj.injOn
  refine ⟨hFin.toFinset, ZFSet.ext fun u ↦ ?_⟩; rw [mem_suppToZF_iff]
  refine ⟨fun hu ↦ ?_, fun ⟨t, ht, hEq⟩ ↦ hEq ▸ (hFin.mem_toFinset.mp ht)⟩
  obtain ⟨i, k, r, rfl⟩ := mem_idx3Space_iff.mp (hEsub hu)
  exact ⟨(i, k, r), hFin.mem_toFinset.mpr hu, rfl⟩

private lemma isDef_rhoZF {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ) :
    M.StDef 1 (fun xs ↦
      (∀ z ∈ (xs 0).1, ∃ i k k' : ZFSet.{0}, i ∈ ZFSet.omega.{0} ∧
        k ∈ natZF n ∧ k' ∈ natZF n ∧ z = ZFSet.pair i (ZFSet.pair k k')) ∧
      (∀ i k k' : ZFSet.{0}, ZFSet.pair i (ZFSet.pair k k') ∈ (xs 0).1 →
        (∀ k₀ ∈ natZF n, ∃ k₁ ∈ natZF n, ZFSet.pair i (ZFSet.pair k₀ k₁) ∈ (xs 0).1) ∧
        (∀ k₀ k₁ k₂ : ZFSet.{0}, ZFSet.pair i (ZFSet.pair k₀ k₁) ∈ (xs 0).1 →
          ZFSet.pair i (ZFSet.pair k₀ k₂) ∈ (xs 0).1 → k₁ = k₂) ∧
        (∀ k₁ k₂ k₀ : ZFSet.{0}, ZFSet.pair i (ZFSet.pair k₁ k₀) ∈ (xs 0).1 →
          ZFSet.pair i (ZFSet.pair k₂ k₀) ∈ (xs 0).1 → k₁ = k₂) ∧
        (∀ k₁ ∈ natZF n, ∃ k₀ ∈ natZF n, ZFSet.pair i (ZFSet.pair k₀ k₁) ∈ (xs 0).1) ∧
        (∃ a b : ZFSet.{0}, ZFSet.pair i (ZFSet.pair a b) ∈ (xs 0).1 ∧ a ≠ b))) := by
  let htr := hZF.isTransitiveClass
  let ωM : M := ⟨ZFSet.omega.{0}, ZFSet.omega_eq_toZFSet_omega0.{0} ▸ hZF.stOmg0_toZFSet_mem⟩
  let nM : M := ⟨natZF n, vOmega_subset_of_isZFModel hZF (natZF_mem_vOmega n)⟩
  refine StDef.congr (fun xs ↦ ?_) <|
    (StDef.all ((StDef.of_mem 0 1).imp (StDef.ex (StDef.ex (StDef.ex
      (((StDef.of_mem_const 2 ωM).and ((StDef.of_mem_const 1 nM).and
        (StDef.of_mem_const 0 nM))).and (stDef_isTriplePair htr 3 2 1 0))))))).and <|
    (StDef.all (StDef.all (StDef.all ((stDef_triplePairMem htr 2 1 0 3).imp <|
      ((stDef_tpDom htr nM).relabel ![2, 3]).and <|
      (stDef_tpFun htr 2 3).and <| (stDef_tpInj htr 2 3).and <|
      ((stDef_tpRan htr nM).relabel ![2, 3]).and <|
      (StDef.ex (StDef.ex ((stDef_triplePairMem htr 4 1 0 5).and (StDef.of_eq 1 0).not)))))))
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr ?_ ?_
  · refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
    · obtain ⟨i, k, k', hi, hk, hk', ez⟩ := h z.1 hz
      exact ⟨⟨i, htr.mem_of_mem ωM.2 hi⟩, ⟨k, htr.mem_of_mem nM.2 hk⟩,
        ⟨k', htr.mem_of_mem nM.2 hk'⟩, ⟨hi, hk, hk'⟩, ez⟩
    · obtain ⟨i, k, k', ⟨hi, hk, hk'⟩, ez⟩ := h ⟨z, htr.mem_of_mem (xs 0).2 hz⟩ hz
      exact ⟨i.1, k.1, k'.1, hi, hk, hk', ez⟩
  · refine ⟨fun h i k k' hm ↦ ?_, fun h i k k' hm ↦ ?_⟩
    · obtain ⟨h1, h2, h3, h4, a, b, hab, hne⟩ := h i.1 k.1 k'.1 hm
      let t := triplePair_mem_M htr (xs 0).2 hab
      exact ⟨h1, h2, h3, h4, ⟨a, t.2.1⟩, ⟨b, t.2.2⟩, hab, fun he ↦ hne (congrArg Subtype.val he)⟩
    · let t := triplePair_mem_M htr (xs 0).2 hm
      obtain ⟨h1, h2, h3, h4, a, b, hab, hne⟩ := h ⟨i, t.1⟩ ⟨k, t.2.1⟩ ⟨k', t.2.2⟩ hm
      exact ⟨h1, h2, h3, h4, a.1, b.1, hab, fun he ↦ hne (Subtype.ext he)⟩

private lemma isDef_sigmaZF {M : ZFClass.{0}} (hZF : M.IsZFModel) :
    M.StDef 1 (fun xs ↦
      (∀ z ∈ (xs 0).1, ∃ i r r' : ZFSet.{0}, i ∈ ZFSet.omega.{0} ∧
        r ∈ ZFSet.omega.{0} ∧ r' ∈ ZFSet.omega.{0} ∧ r ≠ r' ∧ z = ZFSet.pair i (ZFSet.pair r r')) ∧
      (∀ i r₁ r₂ r' : ZFSet.{0}, ZFSet.pair i (ZFSet.pair r₁ r') ∈ (xs 0).1 →
        ZFSet.pair i (ZFSet.pair r₂ r') ∈ (xs 0).1 → r₁ = r₂) ∧
      (∀ i r r₁ r₂ : ZFSet.{0}, ZFSet.pair i (ZFSet.pair r r₁) ∈ (xs 0).1 →
        ZFSet.pair i (ZFSet.pair r r₂) ∈ (xs 0).1 → r₁ = r₂) ∧
      (∀ i r r' : ZFSet.{0}, ZFSet.pair i (ZFSet.pair r r') ∈ (xs 0).1 →
        (∃ r₀ : ZFSet.{0}, ZFSet.pair i (ZFSet.pair r₀ r) ∈ (xs 0).1) ∧
        (∃ r₁ : ZFSet.{0}, ZFSet.pair i (ZFSet.pair r' r₁) ∈ (xs 0).1))) := by
  let htr := hZF.isTransitiveClass
  let ωM : M := ⟨ZFSet.omega.{0}, ZFSet.omega_eq_toZFSet_omega0.{0} ▸ hZF.stOmg0_toZFSet_mem⟩
  refine StDef.congr (fun xs ↦ ?_) <|
    (StDef.all ((StDef.of_mem 0 1).imp (StDef.ex (StDef.ex (StDef.ex
      (((StDef.of_mem_const 2 ωM).and ((StDef.of_mem_const 1 ωM).and
        ((StDef.of_mem_const 0 ωM).and (StDef.of_eq 1 0).not))).and
          (stDef_isTriplePair htr 3 2 1 0))))))).and <|
    (StDef.all (stDef_tpInj htr 0 1)).and <| (StDef.all (stDef_tpFun htr 0 1)).and <|
    (StDef.all (StDef.all (StDef.all ((stDef_triplePairMem htr 2 1 0 3).imp
      ((StDef.ex (stDef_triplePairMem htr 3 0 2 4)).and
        (StDef.ex (stDef_triplePairMem htr 3 1 0 4)))))))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
    · obtain ⟨i, r, r', hi, hr, hr', hne, ez⟩ := h z.1 hz
      exact ⟨⟨i, htr.mem_of_mem ωM.2 hi⟩, ⟨r, htr.mem_of_mem ωM.2 hr⟩,
        ⟨r', htr.mem_of_mem ωM.2 hr'⟩, ⟨hi, hr, hr', fun he ↦ hne (congrArg Subtype.val he)⟩, ez⟩
    · obtain ⟨i, r, r', ⟨hi, hr, hr', hne⟩, ez⟩ := h ⟨z, htr.mem_of_mem (xs 0).2 hz⟩ hz
      exact ⟨i.1, r.1, r'.1, hi, hr, hr', fun he ↦ hne (Subtype.ext he), ez⟩
  · exact ⟨fun h i a b c m1 m2 ↦ h i.1 a b c m1 m2,
      fun h i a b c m1 m2 ↦ h ⟨i, (triplePair_mem_M htr (xs 0).2 m1).1⟩ a b c m1 m2⟩
  · exact ⟨fun h i a b c m1 m2 ↦ h i.1 a b c m1 m2,
      fun h i a b c m1 m2 ↦ h ⟨i, (triplePair_mem_M htr (xs 0).2 m1).1⟩ a b c m1 m2⟩
  · refine ⟨fun h i r r' hm ↦ ?_, fun h i r r' hm ↦ ?_⟩
    · obtain ⟨⟨r₀, h1⟩, ⟨r₁, h2⟩⟩ := h i.1 r.1 r'.1 hm
      exact ⟨⟨⟨r₀, (triplePair_mem_M htr (xs 0).2 h1).2.1⟩, h1⟩,
        ⟨⟨r₁, (triplePair_mem_M htr (xs 0).2 h2).2.2⟩, h2⟩⟩
    · let t := triplePair_mem_M htr (xs 0).2 hm
      obtain ⟨⟨r₀, h1⟩, ⟨r₁, h2⟩⟩ := h ⟨i, t.1⟩ ⟨r, t.2.1⟩ ⟨r', t.2.2⟩ hm
      exact ⟨⟨r₀.1, h1⟩, ⟨r₁.1, h2⟩⟩

theorem isDef_isGPermZF {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ) :
    M.StDef 1 (fun xs ↦ IsGPermZF n (xs 0).1) := by
  let htr := hZF.isTransitiveClass
  let vM : M := ⟨vOmega, vOmega_mem_of_isZFModel hZF⟩
  refine StDef.congr (fun xs ↦ ?_) <| (StDef.of_mem_const 0 vM).and <|
    StDef.ex (StDef.ex ((stDef_isPair htr 2 1 0).and <|
      (((isDef_rhoZF hZF n).relabel ![1]).and ((isDef_sigmaZF hZF).relabel ![0]))))
  simp only [IsGPermZF, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨ρ, σ, hEq, h⟩ ↦ ⟨⟨ρ, pair_left_mem htr (hEq ▸ (xs 0).2)⟩,
        ⟨σ, pair_right_mem htr (hEq ▸ (xs 0).2)⟩, hEq, h⟩,
     fun ⟨ρ, σ, hEq, h⟩ ↦ ⟨ρ.1, σ.1, hEq, h⟩⟩

theorem gPermSet_mem {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ) : gPermSet n ∈ M :=
  (isDef_isGPermZF hZF n).sep_mem hZF.isTransitiveClass hZF.satisfiesComprehension
    (vOmega_mem_of_isZFModel hZF)

theorem suppSet_mem {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ) : suppSet n ∈ M :=
  (((ZFClass.isDef_sub hZF.isTransitiveClass).relabel ![1, 0]).fix
      ⟨idx3Space n, idx3Space_mem_of_isZFModel hZF n⟩).sep_mem
    hZF.isTransitiveClass hZF.satisfiesComprehension (vOmega_mem_of_isZFModel hZF)

/-- First-order predicate asserting that `gZF` fixes every coordinate in support `E`. -/
def IsFixedZF (_n : ℕ) (E gZF : ZFSet.{0}) : Prop :=
  ∃ ρSet σSet : ZFSet.{0}, gZF = ZFSet.pair ρSet σSet ∧
    ∀ u ∈ E, ∀ i k r : ZFSet.{0}, u = ZFSet.pair (ZFSet.pair i k) r →
      (∀ k' : ZFSet.{0}, ZFSet.pair i (ZFSet.pair k k') ∈ ρSet → k' = k) ∧
      (∀ r' : ZFSet.{0}, ZFSet.pair i (ZFSet.pair r r') ∈ σSet → r' = r)

theorem isFixedZF_def (n : ℕ) (E gZF : ZFSet.{0}) :
    IsFixedZF n E gZF = (∃ ρSet σSet : ZFSet.{0}, gZF = ZFSet.pair ρSet σSet ∧
      ∀ u ∈ E, ∀ i k r : ZFSet.{0}, u = ZFSet.pair (ZFSet.pair i k) r →
        (∀ k' : ZFSet.{0}, ZFSet.pair i (ZFSet.pair k k') ∈ ρSet → k' = k) ∧
        (∀ r' : ZFSet.{0}, ZFSet.pair i (ZFSet.pair r r') ∈ σSet → r' = r)) := by rfl

theorem isFixedZF_gPermToZF_iff {n : ℕ} {EFin : Finset (ℕ × Fin n × ℕ)} {g : GPerm n} :
    IsFixedZF n (suppToZF n EFin) (gPermToZF n g) ↔ g ∈ fixSubgroup n EFin := by
  rw [isFixedZF_def, gPermToZF_eq_pair, mem_fixSubgroup_iff]
  refine ⟨fun ⟨ρSet, σSet, hEq, hfix⟩ ⟨i, k, r⟩ ht ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have ⟨hk, hr⟩ := hfix (sockIdx3 i k r) (mem_suppToZF_iff.mpr ⟨(i, k, r), ht, rfl⟩)
      (natZF i) (natZF k.1) (natZF r) (sockIdx3_def i k r)
    refine ⟨?_, ?_⟩
    · by_cases h1 : g.ρ i = 1
      · simp [h1]
      · exact Fin.ext (natZF_injective (hk _ (mem_gPermRhoZF_iff.mpr ⟨i, k, h1, rfl⟩)))
    · by_contra hne
      exact hne (natZF_injective (hr _ (mem_gPermSigmaZF_iff.mpr ⟨i, r, hne, rfl⟩)))
  · refine ⟨gPermRhoZF n g, gPermSigmaZF n g, rfl, fun u hu i k r huEq ↦ ?_⟩
    obtain ⟨⟨i₀, k₀, r₀⟩, ht, rfl⟩ := mem_suppToZF_iff.mp hu
    rw [sockIdx3_def] at huEq
    obtain ⟨h12, er⟩ := ZFSet.pair_injective huEq; obtain ⟨ei, ek⟩ := ZFSet.pair_injective h12
    subst ei ek er; obtain ⟨hg1, hg2⟩ := hg (i₀, k₀, r₀) ht
    refine ⟨fun k' hk' ↦ ?_, fun r' hr' ↦ ?_⟩
    · obtain ⟨_, _, _, ei1, ek1, ek'⟩ := rho_decode_pair hk'
      obtain rfl := natZF_injective ei1; obtain rfl := Fin.ext (natZF_injective ek1); rw [ek', hg1]
    · obtain ⟨_, _, hr1, ei1, er1, _⟩ := sigma_decode_pair hr'
      obtain rfl := natZF_injective ei1; obtain rfl := natZF_injective er1; exact (hr1 hg2).elim

theorem isDef_isFixedZF {M : ZFClass.{0}} (hM : M.IsTransitiveClass) (n : ℕ) :
    M.StDef 2 (fun xs ↦ IsFixedZF n (xs 0).1 (xs 1).1) := by
  refine StDef.congr (fun xs ↦ ?_) <|
    StDef.ex (StDef.ex ((stDef_isPair hM 3 1 0).and <|
      StDef.all ((StDef.of_mem 0 3).imp (StDef.all (StDef.all (StDef.all
        ((stDef_sockIdx3Eq hM 3 2 1 0).imp <|
          (StDef.all ((stDef_triplePairMem hM 3 2 0 6).imp (StDef.of_eq 0 2))).and
          (StDef.all ((stDef_triplePairMem hM 3 1 0 5).imp (StDef.of_eq 0 1))))))))))
  simp only [IsFixedZF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun ⟨ρ, σ, hEq, h⟩ ↦ ⟨⟨ρ, pair_left_mem hM (hEq ▸ (xs 1).2)⟩,
      ⟨σ, pair_right_mem hM (hEq ▸ (xs 1).2)⟩, hEq, fun u hu i k r hue ↦ ?_⟩,
    fun ⟨ρ, σ, hEq, h⟩ ↦ ⟨ρ.1, σ.1, hEq, fun u hu i k r hue ↦ ?_⟩⟩
  · obtain ⟨hk, hr⟩ := h u.1 hu i.1 k.1 r.1 hue
    exact ⟨fun k' hk' ↦ Subtype.ext (hk k'.1 hk'), fun r' hr' ↦ Subtype.ext (hr r'.1 hr')⟩
  · have huM := hM.mem_of_mem (xs 0).2 hu; have hp := pair_left_mem hM (hue ▸ huM)
    obtain ⟨hk, hr⟩ := h ⟨u, huM⟩ hu ⟨i, pair_left_mem hM hp⟩
      ⟨k, pair_right_mem hM hp⟩ ⟨r, pair_right_mem hM (hue ▸ huM)⟩ hue
    exact ⟨fun k' hk' ↦ congrArg Subtype.val (hk ⟨k', (triplePair_mem_M hM ρ.2 hk').2.2⟩ hk'),
      fun r' hr' ↦ congrArg Subtype.val (hr ⟨r', (triplePair_mem_M hM σ.2 hr').2.2⟩ hr')⟩

theorem fixSubgroupZF_mem {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ)
    {E : ZFSet.{0}} (hE : E ∈ M) : ((gPermSet n).sep (IsFixedZF n E)) ∈ M :=
  ((isDef_isFixedZF hZF.isTransitiveClass n).fix ⟨E, hE⟩).sep_mem
    hZF.isTransitiveClass hZF.satisfiesComprehension (gPermSet_mem hZF n)

/-! ### 2. Definability of `actCond` and `actName` in `M.IsZFModel` -/

/-- First-order graph of `actIdx3 n g` for `u ∈ idx3Space n` under `gZF = gPermToZF n g`. -/
def actIdx3RelZF (n : ℕ) (gZF u u' : ZFSet.{0}) : Prop :=
  u ∈ idx3Space n ∧ ∃ ρSet σSet : ZFSet.{0}, gZF = ZFSet.pair ρSet σSet ∧
    ∃ i k r k' r' : ZFSet.{0}, u = ZFSet.pair (ZFSet.pair i k) r ∧
      u' = ZFSet.pair (ZFSet.pair i k') r' ∧
      (ZFSet.pair i (ZFSet.pair k k') ∈ ρSet ∨
        (k' = k ∧ ¬ ∃ b : ZFSet.{0}, ZFSet.pair i (ZFSet.pair k b) ∈ ρSet)) ∧
      (ZFSet.pair i (ZFSet.pair r r') ∈ σSet ∨
        (r' = r ∧ ¬ ∃ b : ZFSet.{0}, ZFSet.pair i (ZFSet.pair r b) ∈ σSet))

/-- First-order graph of `actIdx4 n g` for `u ∈ idx4Space n` under `gZF = gPermToZF n g`. -/
def actIdx4RelZF (n : ℕ) (gZF u u' : ZFSet.{0}) : Prop :=
  ∃ u₃ u₃' m : ZFSet.{0}, m ∈ ZFSet.omega.{0} ∧
    u = ZFSet.pair u₃ m ∧ u' = ZFSet.pair u₃' m ∧ actIdx3RelZF n gZF u₃ u₃'

/-- First-order graph of `actCond n g` on `cohenSocksPoset n` under `gZF = gPermToZF n g`. -/
def actCondRelZF (n : ℕ) (gZF p p' : ZFSet.{0}) : Prop :=
  p ∈ cohenSocksPoset n ∧ p' ∈ cohenSocksPoset n ∧
  (∀ u v : ZFSet.{0}, ZFSet.pair u v ∈ p →
    ∃ u' : ZFSet.{0}, actIdx4RelZF n gZF u u' ∧ ZFSet.pair u' v ∈ p') ∧
  (∀ u' v : ZFSet.{0}, ZFSet.pair u' v ∈ p' →
    ∃ u : ZFSet.{0}, ZFSet.pair u v ∈ p ∧ actIdx4RelZF n gZF u u')

theorem actIdx3RelZF_def (n : ℕ) (gZF u u' : ZFSet.{0}) :
    actIdx3RelZF n gZF u u' = (u ∈ idx3Space n ∧ ∃ ρSet σSet : ZFSet.{0},
      gZF = ZFSet.pair ρSet σSet ∧ ∃ i k r k' r' : ZFSet.{0}, u = ZFSet.pair (ZFSet.pair i k) r ∧
        u' = ZFSet.pair (ZFSet.pair i k') r' ∧
        (ZFSet.pair i (ZFSet.pair k k') ∈ ρSet ∨
          (k' = k ∧ ¬ ∃ b : ZFSet.{0}, ZFSet.pair i (ZFSet.pair k b) ∈ ρSet)) ∧
        (ZFSet.pair i (ZFSet.pair r r') ∈ σSet ∨
          (r' = r ∧ ¬ ∃ b : ZFSet.{0}, ZFSet.pair i (ZFSet.pair r b) ∈ σSet))) := by rfl

theorem actIdx4RelZF_def (n : ℕ) (gZF u u' : ZFSet.{0}) :
    actIdx4RelZF n gZF u u' = (∃ u₃ u₃' m : ZFSet.{0}, m ∈ ZFSet.omega.{0} ∧
      u = ZFSet.pair u₃ m ∧ u' = ZFSet.pair u₃' m ∧ actIdx3RelZF n gZF u₃ u₃') := by rfl

theorem actCondRelZF_def (n : ℕ) (gZF p p' : ZFSet.{0}) :
    actCondRelZF n gZF p p' = (p ∈ cohenSocksPoset n ∧ p' ∈ cohenSocksPoset n ∧
      (∀ u v : ZFSet.{0}, ZFSet.pair u v ∈ p →
        ∃ u' : ZFSet.{0}, actIdx4RelZF n gZF u u' ∧ ZFSet.pair u' v ∈ p') ∧
      (∀ u' v : ZFSet.{0}, ZFSet.pair u' v ∈ p' →
        ∃ u : ZFSet.{0}, ZFSet.pair u v ∈ p ∧ actIdx4RelZF n gZF u u')) := by rfl

theorem actIdx3RelZF_gPermToZF_iff {n : ℕ} {g : GPerm n} {u u' : ZFSet.{0}} :
    actIdx3RelZF n (gPermToZF n g) u u' ↔ u ∈ idx3Space n ∧ u' = actIdx3 n g u := by
  rw [actIdx3RelZF_def, gPermToZF_eq_pair]
  refine ⟨fun ⟨hu, ρ, σ, hEq, i, k, r, k', r', huEq, hu'Eq, hρ, hσ⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, hu'⟩ ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    obtain ⟨i₀, k₀, r₀, rfl⟩ := mem_idx3Space_iff.mp hu
    rw [sockIdx3_def] at huEq
    obtain ⟨h12, er⟩ := ZFSet.pair_injective huEq; obtain ⟨ei, ek⟩ := ZFSet.pair_injective h12
    subst ei ek er
    have hk' : k' = natZF (g.ρ i₀ k₀).1 := by
      rcases hρ with hm | ⟨rfl, hnot⟩
      · obtain ⟨_, _, _, ei, ek, ek'⟩ := rho_decode_pair hm
        obtain rfl := natZF_injective ei; obtain rfl := Fin.ext (natZF_injective ek); exact ek'
      · by_cases h1 : g.ρ i₀ = 1
        · simp [h1]
        · exact (hnot ⟨_, mem_gPermRhoZF_iff.mpr ⟨i₀, k₀, h1, rfl⟩⟩).elim
    have hr' : r' = natZF (g.σ i₀ r₀) := by
      rcases hσ with hm | ⟨rfl, hnot⟩
      · obtain ⟨_, _, _, ei, er, er'⟩ := sigma_decode_pair hm
        obtain rfl := natZF_injective ei; obtain rfl := natZF_injective er; exact er'
      · by_contra hne
        exact hnot ⟨_, mem_gPermSigmaZF_iff.mpr ⟨i₀, r₀, fun h ↦ hne (congrArg natZF h.symm), rfl⟩⟩
    rw [hu'Eq, hk', hr', actIdx3_sockIdx3, sockIdx3_def]
  · obtain ⟨i₀, k₀, r₀, rfl⟩ := mem_idx3Space_iff.mp hu
    refine ⟨hu, gPermRhoZF n g, gPermSigmaZF n g, rfl,
      natZF i₀, natZF k₀.1, natZF r₀, natZF (g.ρ i₀ k₀).1, natZF (g.σ i₀ r₀),
      sockIdx3_def i₀ k₀ r₀, by rw [hu', actIdx3_sockIdx3, sockIdx3_def], ?_, ?_⟩
    · by_cases h1 : g.ρ i₀ = 1
      · refine .inr ⟨by simp [h1], fun ⟨b, hb⟩ ↦ ?_⟩
        obtain ⟨_, _, hi1, ei, _⟩ := rho_decode_pair hb; exact hi1 (natZF_injective ei ▸ h1)
      · exact .inl (mem_gPermRhoZF_iff.mpr ⟨i₀, k₀, h1, rfl⟩)
    · by_cases h1 : g.σ i₀ r₀ = r₀
      · refine .inr ⟨by rw [h1], fun ⟨b, hb⟩ ↦ ?_⟩
        obtain ⟨_, _, hr1, ei, er, _⟩ := sigma_decode_pair hb
        obtain rfl := natZF_injective ei; obtain rfl := natZF_injective er; exact hr1 h1
      · exact .inl (mem_gPermSigmaZF_iff.mpr ⟨i₀, r₀, h1, rfl⟩)

theorem actIdx4RelZF_gPermToZF_iff {n : ℕ} {g : GPerm n} {u u' : ZFSet.{0}} :
    actIdx4RelZF n (gPermToZF n g) u u' ↔ u ∈ idx4Space n ∧ u' = actIdx4 n g u := by
  rw [actIdx4RelZF_def]
  refine ⟨fun ⟨u₃, u₃', m, hm, hu, hu', h3⟩ ↦ ?_, fun ⟨hu, hu'⟩ ↦ ?_⟩
  · obtain ⟨hu₃, rfl⟩ := actIdx3RelZF_gPermToZF_iff.mp h3
    obtain ⟨i, k, r, rfl⟩ := mem_idx3Space_iff.mp hu₃
    obtain ⟨m₀, rfl⟩ := mem_omega_iff_exists_natZF.mp hm
    have huEq : u = sockIdx4 i k r m₀ := hu.trans (sockIdx4_def i k r m₀).symm
    exact ⟨huEq ▸ sockIdx4_mem_idx4Space i k r m₀,
      hu'.trans (by rw [huEq, actIdx4_sockIdx4, actIdx3_sockIdx3, sockIdx4_def])⟩
  · obtain ⟨i, k, r, m, rfl⟩ := mem_idx4Space_iff.mp hu
    exact ⟨sockIdx3 i k r, actIdx3 n g (sockIdx3 i k r), natZF m, natZF_mem_omega m,
      sockIdx4_def i k r m, by rw [hu', actIdx4_sockIdx4, actIdx3_sockIdx3, sockIdx4_def],
      actIdx3RelZF_gPermToZF_iff.mpr ⟨sockIdx3_mem_idx3Space i k r, rfl⟩⟩

theorem actCondRelZF_gPermToZF_iff {n : ℕ} {g : GPerm n} {p p' : ZFSet.{0}} :
    actCondRelZF n (gPermToZF n g) p p' ↔ p ∈ cohenSocksPoset n ∧ p' = actCond n g p := by
  rw [actCondRelZF_def]
  refine ⟨fun ⟨hp, hp', h1, h2⟩ ↦ ⟨hp, ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩,
    fun ⟨hp, hEq⟩ ↦ ⟨hp, hEq ▸ actCond_mem_poset g hp, fun u v huv ↦ ?_, fun u' v hu'v ↦ ?_⟩⟩
  · obtain ⟨u', _, v, _, rfl⟩ := ZFSet.mem_prod.mp ((mem_cohenSocksPoset_iff.mp hp').2.1 hz)
    obtain ⟨u, hup, hu4⟩ := h2 u' v hz; obtain ⟨_, rfl⟩ := actIdx4RelZF_gPermToZF_iff.mp hu4
    exact pair_mem_actCond_iff.mpr ⟨u, hup, rfl⟩
  · obtain ⟨u', _, v, _, rfl⟩ :=
      ZFSet.mem_prod.mp ((mem_cohenSocksPoset_iff.mp (actCond_mem_poset g hp)).2.1 hz)
    obtain ⟨u, hup, rfl⟩ := pair_mem_actCond_iff.mp hz; obtain ⟨u'', hu4, hmem⟩ := h1 u v hup
    obtain ⟨_, rfl⟩ := actIdx4RelZF_gPermToZF_iff.mp hu4; exact hmem
  · have hu := (ZFSet.pair_mem_prod.mp ((mem_cohenSocksPoset_iff.mp hp).2.1 huv)).1
    exact ⟨actIdx4 n g u, actIdx4RelZF_gPermToZF_iff.mpr ⟨hu, rfl⟩,
      hEq ▸ pair_mem_actCond_iff.mpr ⟨u, huv, rfl⟩⟩
  · obtain ⟨u, hup, rfl⟩ := pair_mem_actCond_iff.mp (hEq ▸ hu'v)
    exact ⟨u, hup, actIdx4RelZF_gPermToZF_iff.mpr
      ⟨(ZFSet.pair_mem_prod.mp ((mem_cohenSocksPoset_iff.mp hp).2.1 hup)).1, rfl⟩⟩

theorem isDef_actIdx3RelZF {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ) :
    M.StDef 3 (fun xs ↦ actIdx3RelZF n (xs 0).1 (xs 1).1 (xs 2).1) := by
  let htr := hZF.isTransitiveClass
  let idxM : M := ⟨idx3Space n, idx3Space_mem_of_isZFModel hZF n⟩
  refine StDef.congr (fun xs ↦ ?_) <| (StDef.of_mem_const 1 idxM).and <| StDef.ex (StDef.ex
    ((stDef_isPair htr 2 1 0).and <| StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex
      ((stDef_sockIdx3Eq htr 8 4 3 2).and ((stDef_sockIdx3Eq htr 9 4 1 0).and
        (((stDef_triplePairMem htr 4 3 1 6).or
          ((StDef.of_eq 1 3).and (StDef.ex (stDef_triplePairMem htr 5 4 0 7)).not)).and
        ((stDef_triplePairMem htr 4 2 0 5).or
          ((StDef.of_eq 0 2).and (StDef.ex (stDef_triplePairMem htr 5 3 0 6)).not)))))))))))
  simp only [actIdx3RelZF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨ρ, σ, hEq, i, k, r, k', r', hu, hu', hρ, hσ⟩ ↦ ?_,
     fun ⟨ρ, σ, hEq, i, k, r, k', r', hu, hu', hρ, hσ⟩ ↦ ?_⟩
  · have hu1 := pair_left_mem htr (hu ▸ (xs 1).2); have hu2 := pair_left_mem htr (hu' ▸ (xs 2).2)
    refine ⟨⟨ρ, pair_left_mem htr (hEq ▸ (xs 0).2)⟩, ⟨σ, pair_right_mem htr (hEq ▸ (xs 0).2)⟩,
      hEq, ⟨i, pair_left_mem htr hu1⟩, ⟨k, pair_right_mem htr hu1⟩,
      ⟨r, pair_right_mem htr (hu ▸ (xs 1).2)⟩, ⟨k', pair_right_mem htr hu2⟩,
      ⟨r', pair_right_mem htr (hu' ▸ (xs 2).2)⟩, hu, hu',
      hρ.imp id fun ⟨hk, hn⟩ ↦ ⟨Subtype.ext hk, fun ⟨b, hb⟩ ↦ hn ⟨b.1, hb⟩⟩,
      hσ.imp id fun ⟨hr, hn⟩ ↦ ⟨Subtype.ext hr, fun ⟨b, hb⟩ ↦ hn ⟨b.1, hb⟩⟩⟩
  · exact ⟨ρ.1, σ.1, hEq, i.1, k.1, r.1, k'.1, r'.1, hu, hu',
      hρ.imp id fun ⟨hk, hn⟩ ↦ ⟨congrArg Subtype.val hk,
        fun ⟨b, hb⟩ ↦ hn ⟨⟨b, (triplePair_mem_M htr ρ.2 hb).2.2⟩, hb⟩⟩,
      hσ.imp id fun ⟨hr, hn⟩ ↦ ⟨congrArg Subtype.val hr,
        fun ⟨b, hb⟩ ↦ hn ⟨⟨b, (triplePair_mem_M htr σ.2 hb).2.2⟩, hb⟩⟩⟩

theorem isDef_actIdx4RelZF {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ) :
    M.StDef 3 (fun xs ↦ actIdx4RelZF n (xs 0).1 (xs 1).1 (xs 2).1) := by
  let htr := hZF.isTransitiveClass
  let ωM : M := ⟨ZFSet.omega.{0}, ZFSet.omega_eq_toZFSet_omega0.{0} ▸ hZF.stOmg0_toZFSet_mem⟩
  refine StDef.congr (fun xs ↦ ?_) <| StDef.ex (StDef.ex (StDef.ex ((StDef.of_mem_const 0 ωM).and
    ((stDef_isPair htr 4 2 0).and ((stDef_isPair htr 5 1 0).and
      ((isDef_actIdx3RelZF hZF n).relabel ![3, 2, 1]))))))
  simp only [actIdx4RelZF, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨fun ⟨u₃, u₃', m, hm, hu, hu', h3⟩ ↦ ⟨⟨u₃, pair_left_mem htr (hu ▸ (xs 1).2)⟩,
      ⟨u₃', pair_left_mem htr (hu' ▸ (xs 2).2)⟩, ⟨m, pair_right_mem htr (hu ▸ (xs 1).2)⟩,
      hm, hu, hu', h3⟩, fun ⟨u₃, u₃', m, hm, hu, hu', h3⟩ ↦ ⟨u₃.1, u₃'.1, m.1, hm, hu, hu', h3⟩⟩

theorem isDef_actCondRelZF {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ) :
    M.StDef 3 (fun xs ↦ actCondRelZF n (xs 0).1 (xs 1).1 (xs 2).1) := by
  let htr := hZF.isTransitiveClass
  let pM : M := ⟨cohenSocksPoset n, cohenSocksPoset_mem hZF n⟩
  refine StDef.congr (fun xs ↦ ?_) <| (StDef.of_mem_const 1 pM).and ((StDef.of_mem_const 2 pM).and
    ((StDef.all (StDef.all ((stDef_pairMem htr 1 0 3).imp (StDef.ex
      (((isDef_actIdx4RelZF hZF n).relabel ![3, 2, 0]).and (stDef_pairMem htr 0 1 5)))))).and
     (StDef.all (StDef.all ((stDef_pairMem htr 1 0 4).imp (StDef.ex
      ((stDef_pairMem htr 0 1 4).and ((isDef_actIdx4RelZF hZF n).relabel ![3, 0, 2]))))))))
  simp only [actCondRelZF, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun h u v hm ↦ ?_, fun h u v hm ↦ ?_⟩
    · obtain ⟨u', hu4, hm'⟩ := h u.1 v.1 hm
      exact ⟨⟨u', pair_left_mem htr (htr.mem_of_mem (xs 2).2 hm')⟩, hu4, hm'⟩
    · obtain ⟨u', hu4, hm'⟩ := h ⟨u, pair_left_mem htr (htr.mem_of_mem (xs 1).2 hm)⟩
        ⟨v, pair_right_mem htr (htr.mem_of_mem (xs 1).2 hm)⟩ hm
      exact ⟨u'.1, hu4, hm'⟩
  · refine ⟨fun h u' v hm ↦ ?_, fun h u' v hm ↦ ?_⟩
    · obtain ⟨u, hm', hu4⟩ := h u'.1 v.1 hm
      exact ⟨⟨u, pair_left_mem htr (htr.mem_of_mem (xs 1).2 hm')⟩, hm', hu4⟩
    · obtain ⟨u, hm', hu4⟩ := h ⟨u', pair_left_mem htr (htr.mem_of_mem (xs 2).2 hm)⟩
        ⟨v, pair_right_mem htr (htr.mem_of_mem (xs 2).2 hm)⟩ hm
      exact ⟨u.1, hm', hu4⟩

/-- Witness predicate for recursive construction of `actName n g τ` inside `M`. -/
def IsActNameWitness (M : ZFClass.{0}) (n : ℕ) (gZF T f : M) : Prop :=
  T.1.IsTransitive ∧ ZFSet.IsPartialFunc f.1 ∧ f.1.dom = T.1 ∧
  ∀ u : M, u.1 ∈ T.1 → ∀ c : M, ZFSet.pair u.1 c.1 ∈ f.1 →
    ∀ z : M, z.1 ∈ c.1 ↔
      (∃ σ p : M, ZFSet.pair σ.1 p.1 ∈ u.1 ∧ p.1 ∈ cohenSocksPoset n ∧
        ∃ σ' p' : M, ZFSet.pair σ.1 σ'.1 ∈ f.1 ∧ actCondRelZF n gZF.1 p.1 p'.1 ∧
          z.1 = ZFSet.pair σ'.1 p'.1) ∨
      (z.1 ∈ u.1 ∧ ¬ ∃ σ p : M, z.1 = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ cohenSocksPoset n)

theorem isActNameWitness_def (M : ZFClass.{0}) (n : ℕ) (gZF T f : M) :
    IsActNameWitness M n gZF T f = (T.1.IsTransitive ∧ ZFSet.IsPartialFunc f.1 ∧ f.1.dom = T.1 ∧
      ∀ u : M, u.1 ∈ T.1 → ∀ c : M, ZFSet.pair u.1 c.1 ∈ f.1 →
        ∀ z : M, z.1 ∈ c.1 ↔
          (∃ σ p : M, ZFSet.pair σ.1 p.1 ∈ u.1 ∧ p.1 ∈ cohenSocksPoset n ∧
            ∃ σ' p' : M, ZFSet.pair σ.1 σ'.1 ∈ f.1 ∧ actCondRelZF n gZF.1 p.1 p'.1 ∧
              z.1 = ZFSet.pair σ'.1 p'.1) ∨
          (z.1 ∈ u.1 ∧ ¬ ∃ σ p : M, z.1 = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ cohenSocksPoset n)) := by rfl

theorem isDef_isActNameWitness {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ) :
    M.StDef 3 (fun xs ↦ IsActNameWitness M n (xs 0) (xs 1) (xs 2)) := by
  let htr := hZF.isTransitiveClass
  let pM : M := ⟨cohenSocksPoset n, cohenSocksPoset_mem hZF n⟩
  exact StDef.congr (fun xs ↦ by
    simp only [IsActNameWitness, pM, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr eq_comm Iff.rfl) <|
  ((ZFClass.isDef_isTransitive htr).relabel ![1]).and <|
  ((ZFClass.isDef_isPartialFunc htr).relabel ![2]).and <|
  ((ZFClass.isDef_isDom htr).relabel ![2, 1]).and <|
  StDef.all ((StDef.of_mem 0 2).imp (StDef.all ((stDef_pairMem htr 1 0 4).imp (StDef.all
    ((StDef.of_mem 0 1).iff <|
      (StDef.ex (StDef.ex ((stDef_pairMem htr 1 0 4).and ((StDef.of_mem_const 0 pM).and
        (StDef.ex (StDef.ex ((stDef_pairMem htr 3 1 9).and
          (((isDef_actCondRelZF hZF n).relabel ![7, 2, 0]).and (stDef_isPair htr 4 1 0))))))))).or
      ((StDef.of_mem 0 2).and (StDef.ex (StDef.ex
        ((stDef_isPair htr 2 1 0).and (StDef.of_mem_const 0 pM)))).not))))))

theorem isActNameWitness_sound {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ)
    {gZF T f : M} {g : GPerm n} (hg : gZF.1 = gPermToZF n g)
    (hw : IsActNameWitness M n gZF T f) :
    ∀ u ∈ T.1, ∀ c, ZFSet.pair u c ∈ f.1 → c = actName n g u := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  intro u; induction u using rank_wf.induction with
  | h u ih =>
    intro huT c hp
    have huM := htr.mem_of_mem T.2 huT; have hcM := pair_right_mem htr (htr.mem_of_mem f.2 hp)
    have hiff := hw.2.2.2 ⟨u, huM⟩ huT ⟨c, hcM⟩ hp
    ext z; rw [mem_actName_iff]; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · rcases (hiff ⟨z, htr.mem_of_mem hcM hz⟩).mp hz with
        ⟨σ, p, hσp, hpP, σ', p', hσσ', hcond, hzEq⟩ | ⟨hzu, hnot⟩
      · have hσEq := ih σ.1 (ZFSet.rank_lt_of_pair_mem hσp)
          (pair_left_mem_tr hw.1 huT hσp) σ'.1 hσσ'
        obtain ⟨_, hp'Eq⟩ := actCondRelZF_gPermToZF_iff.mp (hg ▸ hcond)
        exact .inl ⟨σ.1, p.1, hσp, hpP, hzEq.trans (by rw [hσEq, hp'Eq])⟩
      · refine .inr ⟨hzu, fun ⟨σ, p, hzEq, hpP⟩ ↦ hnot ⟨⟨σ, pair_left_mem htr
          (by rw [← hzEq]; exact htr.mem_of_mem huM hzu)⟩, ⟨p, pair_right_mem htr
          (by rw [← hzEq]; exact htr.mem_of_mem huM hzu)⟩, hzEq, hpP⟩⟩
    · rcases hz with ⟨σ, p, hσp, hpP, rfl⟩ | ⟨hzu, hnot⟩
      · have hσT := pair_left_mem_tr hw.1 huT hσp
        obtain ⟨σ', hσσ'⟩ := ZFSet.mem_dom_iff.mp (hw.2.2.1.symm ▸ hσT)
        have hσ'M := pair_right_mem htr (htr.mem_of_mem f.2 hσσ')
        have hσEq := ih σ (ZFSet.rank_lt_of_pair_mem hσp) hσT σ' hσσ'
        have hp'M := htr.mem_of_mem (cohenSocksPoset_mem hZF n) (actCond_mem_poset g hpP)
        exact (hiff ⟨_, hrud.pair_mem (hσEq ▸ hσ'M) hp'M⟩).mpr
          (.inl ⟨⟨σ, pair_left_mem htr (htr.mem_of_mem huM hσp)⟩,
            ⟨p, pair_right_mem htr (htr.mem_of_mem huM hσp)⟩, hσp, hpP,
            ⟨σ', hσ'M⟩, ⟨actCond n g p, hp'M⟩, hσσ',
            hg ▸ actCondRelZF_gPermToZF_iff.mpr ⟨hpP, rfl⟩, by dsimp only; rw [hσEq]⟩)
      · exact (hiff ⟨z, htr.mem_of_mem huM hzu⟩).mpr
          (.inr ⟨hzu, fun ⟨σ, p, hzEq, hpP⟩ ↦ hnot ⟨σ.1, p.1, hzEq, hpP⟩⟩)

theorem exists_isActNameWitness {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ)
    (gZF : M) {g : GPerm n} (hg : gZF.1 = gPermToZF n g) (z : ZFSet.{0}) (hzM : z ∈ M) :
    ∃ T f : M, IsActNameWitness M n gZF T f ∧ z ∈ T.1 := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let pM : M := ⟨cohenSocksPoset n, cohenSocksPoset_mem hZF n⟩
  induction z using rank_wf.induction with
  | h z ih =>
    let tc := z.transitiveClosure; have htcM : tc ∈ M := hZF.stTransitiveClsre_mem hzM
    have hdefP : M.StDef 2 (fun xs ↦ ∃ c T f : M, IsActNameWitness M n gZF T f ∧
        (xs 0).1 ∈ T.1 ∧ ZFSet.pair (xs 0).1 c.1 ∈ f.1 ∧ (xs 1).1 = ZFSet.pair (xs 0).1 c.1) :=
      StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex (StDef.ex ((((isDef_isActNameWitness hZF n).fix gZF).relabel ![1, 0]).and
        ((StDef.of_mem 3 1).and ((stDef_pairMem htr 3 2 0).and (stDef_isPair htr 4 3 2))))))
    have huniq : ∀ u : M, u.1 ∈ tc → ∃! p : M, ∃ c T f : M, IsActNameWitness M n gZF T f ∧
        u.1 ∈ T.1 ∧ ZFSet.pair u.1 c.1 ∈ f.1 ∧ p.1 = ZFSet.pair u.1 c.1 := fun u hu ↦ by
      obtain ⟨T, f, hTf, huT⟩ := ih u.1 (rank_lt_tc hu) u.2
      obtain ⟨c, huc⟩ := ZFSet.mem_dom_iff.mp (hTf.2.2.1.symm ▸ huT)
      have hcM := pair_right_mem htr (htr.mem_of_mem f.2 huc)
      refine ⟨⟨_, hrud.pair_mem u.2 hcM⟩, ⟨⟨c, hcM⟩, T, f, hTf, huT, huc, rfl⟩,
        fun p ⟨c', T', f', hTf', huT', huc', hp⟩ ↦ Subtype.ext ?_⟩
      dsimp only; rw [hp, isActNameWitness_sound hZF n hg hTf' u.1 huT' c'.1 huc',
        isActNameWitness_sound hZF n hg hTf u.1 huT c huc]
    obtain ⟨f₀, hf₀M, hf₀⟩ := hdefP.replacement hZF.satisfiesReplacement htcM huniq
    have hf₀_iff : ∀ p, p ∈ f₀ ↔ ∃ u ∈ tc, p = ZFSet.pair u (actName n g u) := fun p ↦ by
      rw [hf₀]
      refine ⟨fun ⟨_, u, hu, c, T, f, hTf, huT, huc, hp⟩ ↦
        ⟨u.1, hu, hp.trans (by rw [isActNameWitness_sound hZF n hg hTf u.1 huT c.1 huc])⟩,
        fun ⟨u, hu, hp⟩ ↦ ?_⟩
      have huM := htr.mem_of_mem htcM hu
      obtain ⟨T, f, hTf, huT⟩ := ih u (rank_lt_tc hu) huM
      obtain ⟨c, huc⟩ := ZFSet.mem_dom_iff.mp (hTf.2.2.1.symm ▸ huT)
      have hcM := pair_right_mem htr (htr.mem_of_mem f.2 huc)
      have hcEq := isActNameWitness_sound hZF n hg hTf u huT c huc
      exact ⟨hp ▸ hrud.pair_mem huM (hcEq ▸ hcM), ⟨u, huM⟩, hu, ⟨c, hcM⟩, T, f, hTf, huT, huc,
        hp.trans (by dsimp only; rw [hcEq])⟩
    let step : M → M → Prop := fun y w ↦
      (∃ σ p σ' p' : M, y.1 = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ cohenSocksPoset n ∧
        ZFSet.pair σ.1 σ'.1 ∈ f₀ ∧ actCondRelZF n gZF.1 p.1 p'.1 ∧ w.1 = ZFSet.pair σ'.1 p'.1) ∨
      (w = y ∧ ¬ ∃ σ p : M, y.1 = ZFSet.pair σ.1 p.1 ∧ p.1 ∈ cohenSocksPoset n)
    have hdefStep : M.StDef 2 (fun xs ↦ step (xs 0) (xs 1)) :=
      StDef.congr (fun xs ↦ by simp only [step, pM, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      (StDef.ex (StDef.ex (StDef.ex (StDef.ex ((stDef_isPair htr 4 3 2).and
        ((StDef.of_mem_const 2 pM).and ((ZFClass.stDef_pairMem_const htr ⟨f₀, hf₀M⟩ 3 1).and
          ((((isDef_actCondRelZF hZF n).fix gZF).relabel ![2, 0]).and
            (stDef_isPair htr 5 1 0))))))))).or
      ((StDef.of_eq 1 0).and (StDef.ex (StDef.ex
        ((stDef_isPair htr 2 1 0).and (StDef.of_mem_const 0 pM)))).not)
    have hstep_iff (y : M) (hy : y.1 ∈ z) (w : M) : step y w ↔
        (∃ σ p : ZFSet.{0}, y.1 = ZFSet.pair σ p ∧ p ∈ cohenSocksPoset n ∧
          w.1 = ZFSet.pair (actName n g σ) (actCond n g p)) ∨
        (w.1 = y.1 ∧ ¬ ∃ σ p : ZFSet.{0}, y.1 = ZFSet.pair σ p ∧ p ∈ cohenSocksPoset n) := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨σ, p, σ', p', hyEq, hpP, hf1, hc1, hwEq⟩ | ⟨hwEq, hnot⟩
        · obtain ⟨_, _, hEq⟩ := (hf₀_iff _).mp hf1; obtain ⟨rfl, hσEq⟩ := ZFSet.pair_injective hEq
          obtain ⟨_, hpEq⟩ := actCondRelZF_gPermToZF_iff.mp (hg ▸ hc1)
          exact .inl ⟨σ.1, p.1, hyEq, hpP, hwEq.trans (by rw [hσEq, hpEq])⟩
        · exact .inr ⟨congrArg Subtype.val hwEq, fun ⟨σ, p, hyEq, hpP⟩ ↦ hnot
            ⟨⟨σ, pair_left_mem htr (hyEq ▸ y.2)⟩, ⟨p, pair_right_mem htr (hyEq ▸ y.2)⟩,
              hyEq, hpP⟩⟩
      · rcases h with ⟨σ, p, hyEq, hpP, hwEq⟩ | ⟨hwEq, hnot⟩
        · have hfp := (hf₀_iff _).mpr ⟨σ, pair_left_mem_tc (hyEq ▸ hy), rfl⟩
          exact .inl ⟨⟨σ, pair_left_mem htr (hyEq ▸ y.2)⟩, ⟨p, pair_right_mem htr (hyEq ▸ y.2)⟩,
            ⟨_, pair_right_mem htr (htr.mem_of_mem hf₀M hfp)⟩,
            ⟨_, htr.mem_of_mem pM.2 (actCond_mem_poset g hpP)⟩,
            hyEq, hpP, hfp, hg ▸ actCondRelZF_gPermToZF_iff.mpr ⟨hpP, rfl⟩, hwEq⟩
        · exact .inr ⟨Subtype.ext hwEq, fun ⟨σ, p, h⟩ ↦ hnot ⟨σ.1, p.1, h⟩⟩
    have huniqC : ∀ y : M, y.1 ∈ z → ∃! w : M, step y w := fun y hy ↦ by
      classical
      by_cases hp : ∃ σ p : ZFSet.{0}, y.1 = ZFSet.pair σ p ∧ p ∈ cohenSocksPoset n
      · obtain ⟨σ, p, hyEq, hpP⟩ := hp
        have hfp := (hf₀_iff _).mpr ⟨σ, pair_left_mem_tc (hyEq ▸ hy), rfl⟩
        refine ⟨⟨_, hrud.pair_mem (pair_right_mem htr (htr.mem_of_mem hf₀M hfp))
            (htr.mem_of_mem pM.2 (actCond_mem_poset g hpP))⟩,
          (hstep_iff y hy _).mpr (.inl ⟨σ, p, hyEq, hpP, rfl⟩), fun w hw ↦ Subtype.ext ?_⟩
        rcases (hstep_iff y hy w).mp hw with ⟨σ₁, p₁, hy1, _, hwEq⟩ | ⟨_, hnot⟩
        · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (hyEq.symm.trans hy1); exact hwEq
        · exact (hnot ⟨σ, p, hyEq, hpP⟩).elim
      · refine ⟨y, (hstep_iff y hy y).mpr (.inr ⟨rfl, hp⟩), fun w hw ↦ Subtype.ext ?_⟩
        rcases (hstep_iff y hy w).mp hw with ⟨σ, p, h⟩ | ⟨hwEq, _⟩
        exacts [(hp ⟨σ, p, h.1, h.2.1⟩).elim, hwEq]
    obtain ⟨cz, hczM, hcz⟩ := hdefStep.replacement hZF.satisfiesReplacement hzM huniqC
    have hczEq : cz = actName n g z := by
      ext w; rw [hcz, mem_actName_iff]
      refine ⟨fun ⟨hwM, y, hyz, hy⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases (hstep_iff y hyz ⟨w, hwM⟩).mp hy with ⟨σ, p, hyEq, hpP, hwEq⟩ | ⟨hwEq, hnot⟩
        · exact .inl ⟨σ, p, hyEq ▸ hyz, hpP, hwEq⟩
        · dsimp only at hwEq; exact .inr ⟨hwEq ▸ hyz, fun ⟨σ, p, h⟩ ↦ hnot ⟨σ, p, hwEq ▸ h⟩⟩
      · rcases h with ⟨σ, p, hmem, hpP, rfl⟩ | ⟨hwz, hnot⟩
        · have hyM := htr.mem_of_mem hzM hmem
          have hfp := (hf₀_iff _).mpr ⟨σ, pair_left_mem_tc hmem, rfl⟩
          exact ⟨hrud.pair_mem (pair_right_mem htr (htr.mem_of_mem hf₀M hfp))
            (htr.mem_of_mem pM.2 (actCond_mem_poset g hpP)), ⟨_, hyM⟩, hmem,
            (hstep_iff ⟨_, hyM⟩ hmem _).mpr (.inl ⟨σ, p, rfl, hpP, rfl⟩)⟩
        · exact ⟨htr.mem_of_mem hzM hwz, ⟨w, htr.mem_of_mem hzM hwz⟩, hwz,
            (hstep_iff ⟨w, htr.mem_of_mem hzM hwz⟩ hwz _).mpr (.inr ⟨rfl, hnot⟩)⟩
    have hf₀P : ZFSet.IsPartialFunc f₀ :=
      ⟨fun p hp ↦ let ⟨u, _, hEq⟩ := (hf₀_iff p).mp hp; ⟨u, actName n g u, hEq⟩,
       fun a b₁ b₂ h1 h2 ↦ by
         obtain ⟨u₁, _, e1⟩ := (hf₀_iff _).mp h1; obtain ⟨u₂, _, e2⟩ := (hf₀_iff _).mp h2
         obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective e1; obtain ⟨hEq, rfl⟩ := ZFSet.pair_injective e2
         rw [hEq]⟩
    have hf₀Dom : f₀.dom = tc := by
      ext u; rw [ZFSet.mem_dom_iff]
      exact ⟨fun ⟨b, hb⟩ ↦ let ⟨u', hu', e⟩ := (hf₀_iff _).mp hb; (ZFSet.pair_injective e).1 ▸ hu',
        fun hu ↦ ⟨actName n g u, (hf₀_iff _).mpr ⟨u, hu, rfl⟩⟩⟩
    let T : ZFSet.{0} := insert z tc; let f : ZFSet.{0} := insert (ZFSet.pair z cz) f₀
    have hf_val : ∀ u c, ZFSet.pair u c ∈ f → c = actName n g u := fun u c hpair ↦ by
      rcases ZFSet.mem_insert_iff.mp hpair with hEq | hp0
      · obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq; rw [h1, h2, hczEq]
      · obtain ⟨u', _, hEq⟩ := (hf₀_iff _).mp hp0
        obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq; rw [h1, h2]
    refine ⟨⟨T, hrud.insert_mem hzM htcM⟩, ⟨f, hrud.insert_mem (hrud.pair_mem hzM hczM) hf₀M⟩,
      ⟨insert_tc_isTransitive z, hf₀P.insert_mem_iff (hf₀Dom.symm ▸ not_mem_tc z), ?_,
        fun u huT c hpair w ↦ ?_⟩, ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
    · ext a; simp only [T, f, ZFSet.mem_dom_iff, ZFSet.mem_insert_iff]
      exact ⟨fun ⟨b, h⟩ ↦ h.elim (fun e ↦ .inl (ZFSet.pair_injective e).1)
          (fun hb ↦ .inr (hf₀Dom ▸ ZFSet.mem_dom_iff.mpr ⟨b, hb⟩)),
        fun h ↦ h.elim (fun e ↦ ⟨_, .inl (by rw [e])⟩)
          (fun ha ↦ ⟨actName n g a, .inr ((hf₀_iff _).mpr ⟨a, ha, rfl⟩)⟩)⟩
    · rw [hf_val u.1 c.1 hpair, mem_actName_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨σ, p, hσp, hpP, hwEq⟩ | ⟨hwu, hnot⟩
        · have hσtc : σ ∈ tc := (ZFSet.mem_insert_iff.mp huT).elim
            (fun e ↦ pair_left_mem_tc (e ▸ hσp))
            (fun hutc ↦ pair_left_mem_tr (ZFSet.isTransitive_transitiveClosure z) hutc hσp)
          have hσpF : ZFSet.pair σ (actName n g σ) ∈ f :=
            ZFSet.mem_insert_of_mem _ ((hf₀_iff _).mpr ⟨σ, hσtc, rfl⟩)
          exact .inl ⟨⟨σ, pair_left_mem htr (htr.mem_of_mem u.2 hσp)⟩,
            ⟨p, pair_right_mem htr (htr.mem_of_mem u.2 hσp)⟩, hσp, hpP,
            ⟨_, pair_right_mem htr (htr.mem_of_mem
              (hrud.insert_mem (hrud.pair_mem hzM hczM) hf₀M) hσpF)⟩,
            ⟨_, htr.mem_of_mem pM.2 (actCond_mem_poset g hpP)⟩,
            hσpF, hg ▸ actCondRelZF_gPermToZF_iff.mpr ⟨hpP, rfl⟩, hwEq⟩
        · exact .inr ⟨hwu, fun ⟨σ, p, hwEq, hpP⟩ ↦ hnot ⟨σ.1, p.1, hwEq, hpP⟩⟩
      · rcases h with ⟨σ, p, hσp, hpP, σ', p', hσσ', hcond, hwEq⟩ | ⟨hwu, hnot⟩
        · obtain ⟨_, hp'Eq⟩ := actCondRelZF_gPermToZF_iff.mp (hg ▸ hcond)
          exact .inl ⟨σ.1, p.1, hσp, hpP, hwEq.trans (by rw [hf_val σ.1 σ'.1 hσσ', hp'Eq])⟩
        · exact .inr ⟨hwu, fun ⟨σ, p, hwEq, hpP⟩ ↦ hnot ⟨⟨σ, pair_left_mem htr
            (by rw [← hwEq]; exact htr.mem_of_mem u.2 hwu)⟩, ⟨p, pair_right_mem htr
            (by rw [← hwEq]; exact htr.mem_of_mem u.2 hwu)⟩, hwEq, hpP⟩⟩

theorem IsZFModel.actName_mem {M : ZFClass.{0}} (hZF : M.IsZFModel) {n : ℕ} (g : GPerm n)
    {τ : ZFSet.{0}} (hτ : τ ∈ M) : actName n g τ ∈ M := by
  let gZF : M := ⟨gPermToZF n g, vOmega_subset_of_isZFModel hZF (gPermToZF_mem_vOmega n g)⟩
  obtain ⟨T, f, hTf, hτT⟩ := exists_isActNameWitness hZF n gZF rfl τ hτ
  obtain ⟨c, hp⟩ := ZFSet.mem_dom_iff.mp (hTf.2.2.1.symm ▸ hτT)
  exact isActNameWitness_sound hZF n rfl hTf τ hτT c hp ▸
    pair_right_mem hZF.isTransitiveClass (hZF.isTransitiveClass.mem_of_mem f.2 hp)

theorem isDef_actName {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ) :
    M.StDef 3 (fun xs ↦ IsGPermZF n (xs 0).1 ∧
      ∃ g : GPerm n, gPermToZF n g = (xs 0).1 ∧ (xs 2).1 = actName n g (xs 1).1) := by
  refine StDef.congr (fun xs ↦ ?_) <| ((isDef_isGPermZF hZF n).relabel ![0]).and <| StDef.ex
    (StDef.ex (((isDef_isActNameWitness hZF n).relabel ![2, 1, 0]).and
      ((StDef.of_mem 3 1).and (stDef_pairMem hZF.isTransitiveClass 3 4 0))))
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun hgZF ↦ ⟨fun ⟨g, hg, hact⟩ ↦ ?_, fun ⟨T, f, hTf, hτT, hp⟩ ↦ ?_⟩
  · obtain ⟨T, f, hTf, hτT⟩ := exists_isActNameWitness hZF n (xs 0) hg.symm (xs 1).1 (xs 1).2
    obtain ⟨c, hp⟩ := ZFSet.mem_dom_iff.mp (hTf.2.2.1.symm ▸ hτT)
    exact ⟨T, f, hTf, hτT,
      (hact.trans (isActNameWitness_sound hZF n hg.symm hTf _ hτT c hp).symm) ▸ hp⟩
  · obtain ⟨g, hg⟩ := exists_gPerm_of_isGPermZF hgZF
    exact ⟨g, hg, isActNameWitness_sound hZF n hg.symm hTf _ hτT _ hp⟩

/-! ### 3. Definability of `IsHS` in `M.IsZFModel` -/

/-- Witness predicate for hereditarily symmetric names (`IsHS n`) inside `M`. -/
def IsHSWitness (M : ZFClass.{0}) (n : ℕ) (T S : M) : Prop :=
  T.1.IsTransitive ∧ S.1 ⊆ T.1 ∧
  ∀ τ : M, τ.1 ∈ T.1 → (τ.1 ∈ S.1 ↔
    (∀ z : M, z.1 ∈ τ.1 → ∃ σ p : M, z.1 = ZFSet.pair σ.1 p.1 ∧
      p.1 ∈ cohenSocksPoset n ∧ σ.1 ∈ S.1) ∧
    ∃ E : M, E.1 ∈ suppSet n ∧ ∀ gZF : M, gZF.1 ∈ gPermSet n → IsFixedZF n E.1 gZF.1 →
      ∃ g : GPerm n, gPermToZF n g = gZF.1 ∧ actName n g τ.1 = τ.1)

theorem isHSWitness_def (M : ZFClass.{0}) (n : ℕ) (T S : M) :
    IsHSWitness M n T S = (T.1.IsTransitive ∧ S.1 ⊆ T.1 ∧
      ∀ τ : M, τ.1 ∈ T.1 → (τ.1 ∈ S.1 ↔
        (∀ z : M, z.1 ∈ τ.1 → ∃ σ p : M, z.1 = ZFSet.pair σ.1 p.1 ∧
          p.1 ∈ cohenSocksPoset n ∧ σ.1 ∈ S.1) ∧
        ∃ E : M, E.1 ∈ suppSet n ∧ ∀ gZF : M, gZF.1 ∈ gPermSet n → IsFixedZF n E.1 gZF.1 →
          ∃ g : GPerm n, gPermToZF n g = gZF.1 ∧ actName n g τ.1 = τ.1)) := by rfl

theorem isDef_isHSWitness {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ) :
    M.StDef 2 (fun xs ↦ IsHSWitness M n (xs 0) (xs 1)) := by
  let htr := hZF.isTransitiveClass
  let pM : M := ⟨cohenSocksPoset n, cohenSocksPoset_mem hZF n⟩
  let sM : M := ⟨suppSet n, suppSet_mem hZF n⟩
  let gM : M := ⟨gPermSet n, gPermSet_mem hZF n⟩
  refine StDef.congr (fun xs ↦ ?_) <| ((ZFClass.isDef_isTransitive htr).relabel ![0]).and <|
    ((ZFClass.isDef_sub htr).relabel ![1, 0]).and <|
    StDef.all ((StDef.of_mem 0 1).imp ((StDef.of_mem 0 2).iff <|
      (StDef.all ((StDef.of_mem 0 1).imp (StDef.ex (StDef.ex ((stDef_isPair htr 2 1 0).and
        ((StDef.of_mem_const 0 pM).and (StDef.of_mem 1 5))))))).and
      (StDef.ex ((StDef.of_mem_const 0 sM).and (StDef.all ((StDef.of_mem_const 0 gM).imp
        (((isDef_isFixedZF htr n).relabel ![1, 0]).imp
          ((isDef_actName hZF n).relabel ![0, 2, 2]))))))))
  simp only [IsHSWitness, pM, sM, gM, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun τ ↦ imp_congr_right fun _ ↦ iff_congr Iff.rfl <|
      and_congr Iff.rfl <| exists_congr fun E ↦ and_congr_right fun _ ↦
        forall_congr' fun gZF ↦ imp_congr_right fun hgMem ↦ imp_congr_right fun _ ↦
          ⟨fun ⟨g, hg, hact⟩ ↦ ⟨mem_gPermSet_iff.mp hgMem, g, hg, hact.symm⟩,
           fun ⟨_, g, hg, hact⟩ ↦ ⟨g, hg, hact.symm⟩⟩

private lemma hasFiniteSupport_iff_ZF {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ)
    (τ : ZFSet.{0}) :
    (∃ E : M, E.1 ∈ suppSet n ∧ ∀ gZF : M, gZF.1 ∈ gPermSet n → IsFixedZF n E.1 gZF.1 →
      ∃ g : GPerm n, gPermToZF n g = gZF.1 ∧ actName n g τ = τ) ↔ HasFiniteSupport n τ := by
  simp only [hasFiniteSupport_iff, isSym_iff]
  refine ⟨fun ⟨E, hES, hfix⟩ ↦ ?_, fun ⟨EFin, hsym⟩ ↦ ?_⟩
  · obtain ⟨EFin, hEEq⟩ := exists_finset_of_mem_suppSet hES
    refine ⟨EFin, fun g hg ↦ ?_⟩
    have hgMem : gPermToZF n g ∈ gPermSet n := mem_gPermSet_iff.mpr (isGPermZF_gPermToZF n g)
    obtain ⟨g', hg', hact⟩ := hfix ⟨_, hZF.isTransitiveClass.mem_of_mem
      (gPermSet_mem hZF n) hgMem⟩ hgMem (hEEq ▸ isFixedZF_gPermToZF_iff.mpr hg)
    exact (gPermToZF_injective n hg').symm ▸ hact
  · refine ⟨⟨suppToZF n EFin, vOmega_subset_of_isZFModel hZF
        (mem_suppSet_iff.mp (suppToZF_mem_suppSet n EFin)).1⟩,
      suppToZF_mem_suppSet n EFin, fun gZF hgMem hfix ↦ ?_⟩
    obtain ⟨g, hg⟩ := exists_gPerm_of_isGPermZF (mem_gPermSet_iff.mp hgMem)
    exact ⟨g, hg, hsym g (isFixedZF_gPermToZF_iff.mp (hg ▸ hfix))⟩

theorem isHSWitness_sound {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ) {T S : M}
    (hw : IsHSWitness M n T S) : ∀ τ ∈ T.1, τ ∈ S.1 ↔ IsHS n τ := by
  let htr := hZF.isTransitiveClass
  intro τ; induction τ using rank_wf.induction with
  | h τ ih =>
    intro hτT; have hτM := htr.mem_of_mem T.2 hτT
    rw [hw.2.2 ⟨τ, hτM⟩ hτT, isHS_iff, hasFiniteSupport_iff_ZF hZF n τ]
    refine and_congr ?_ Iff.rfl
    refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
    · obtain ⟨σ, p, hzEq, hpP, hσS⟩ := h ⟨z, htr.mem_of_mem hτM hz⟩ hz
      dsimp only at hzEq
      exact ⟨σ.1, p.1, hzEq, hpP, (ih σ.1 (ZFSet.rank_lt_of_pair_mem (hzEq ▸ hz))
        (pair_left_mem_tr hw.1 hτT (hzEq ▸ hz))).mp hσS⟩
    · obtain ⟨σ, p, hzEq, hpP, hσHS⟩ := h z.1 hz
      exact ⟨⟨σ, pair_left_mem htr (hzEq ▸ z.2)⟩, ⟨p, pair_right_mem htr (hzEq ▸ z.2)⟩,
        hzEq, hpP, (ih σ (ZFSet.rank_lt_of_pair_mem (hzEq ▸ hz))
          (pair_left_mem_tr hw.1 hτT (hzEq ▸ hz))).mpr hσHS⟩

theorem exists_isHSWitness {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ)
    (z : ZFSet.{0}) (hzM : z ∈ M) : ∃ T S : M, IsHSWitness M n T S ∧ z ∈ T.1 := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  induction z using rank_wf.induction with
  | h z ih =>
    let tc := z.transitiveClosure; have htcM : tc ∈ M := hZF.stTransitiveClsre_mem hzM
    have hdefS : M.StDef 1 (fun xs ↦ ∃ T' S' : M, IsHSWitness M n T' S' ∧ (xs 0).1 ∈ S'.1) :=
      StDef.ex (StDef.ex (((isDef_isHSWitness hZF n).relabel ![1, 0]).and (StDef.of_mem 2 0)))
    let S₀ : ZFSet.{0} := tc.sep fun u ↦ ∃ T' S' : M, IsHSWitness M n T' S' ∧ u ∈ S'.1
    have hS₀M : S₀ ∈ M := hdefS.sep_mem htr hZF.satisfiesComprehension htcM
    have hS₀_iff : ∀ u ∈ tc, u ∈ S₀ ↔ IsHS n u := fun u hu ↦ by
      simp only [S₀, ZFSet.mem_sep, hu, true_and]
      refine ⟨fun ⟨T', S', hw', huS'⟩ ↦ (isHSWitness_sound hZF n hw' u (hw'.2.1 huS')).mp huS',
        fun huHS ↦ ?_⟩
      obtain ⟨T', S', hw', huT'⟩ := ih u (rank_lt_tc hu) (htr.mem_of_mem htcM hu)
      exact ⟨T', S', hw', (isHSWitness_sound hZF n hw' u huT').mpr huHS⟩
    classical
    let T : ZFSet.{0} := insert z tc; let S : ZFSet.{0} := if IsHS n z then insert z S₀ else S₀
    have hSM : S ∈ M := by dsimp only [S]; split_ifs; exacts [hrud.insert_mem hzM hS₀M, hS₀M]
    have hS_iff : ∀ τ ∈ T, τ ∈ S ↔ IsHS n τ := fun τ hτ ↦ by
      rcases ZFSet.mem_insert_iff.mp hτ with rfl | hutc
      · dsimp only [S]; split_ifs with hz
        · exact ⟨fun _ ↦ hz, fun _ ↦ ZFSet.mem_insert _ _⟩
        · exact ⟨fun h ↦ (not_mem_tc τ (ZFSet.mem_sep.mp h).1).elim, fun h ↦ (hz h).elim⟩
      · have hne : τ ≠ z := fun h ↦ by subst h; exact not_mem_tc τ hutc
        dsimp only [S]; split_ifs
        · rw [ZFSet.mem_insert_iff, or_iff_right hne]; exact hS₀_iff τ hutc
        · exact hS₀_iff τ hutc
    have hTtr := insert_tc_isTransitive z
    refine ⟨⟨T, hrud.insert_mem hzM htcM⟩, ⟨S, hSM⟩, ⟨hTtr, ?_, fun τ hτT ↦ ?_⟩,
      ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
    · intro u hu; dsimp only [S] at hu; split_ifs at hu
      · rcases ZFSet.mem_insert_iff.mp hu with rfl | hu0
        exacts [ZFSet.mem_insert _ _, ZFSet.mem_insert_of_mem _ (ZFSet.mem_sep.mp hu0).1]
      · exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_sep.mp hu).1
    · rw [hS_iff τ.1 hτT, isHS_iff, hasFiniteSupport_iff_ZF hZF n τ.1]
      refine and_congr ?_ Iff.rfl; refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
      · obtain ⟨σ, p, hwEq, hpP, hσHS⟩ := h w.1 hw
        exact ⟨⟨σ, pair_left_mem htr (hwEq ▸ w.2)⟩, ⟨p, pair_right_mem htr (hwEq ▸ w.2)⟩,
          hwEq, hpP, (hS_iff σ (pair_left_mem_tr hTtr hτT (hwEq ▸ hw))).mpr hσHS⟩
      · obtain ⟨σ, p, hwEq, hpP, hσS⟩ := h ⟨w, htr.mem_of_mem τ.2 hw⟩ hw
        dsimp only at hwEq
        exact ⟨σ.1, p.1, hwEq, hpP,
          (hS_iff σ.1 (pair_left_mem_tr hTtr hτT (hwEq ▸ hw))).mp hσS⟩

theorem isDef_isHS {M : ZFClass.{0}} (hZF : M.IsZFModel) (n : ℕ) :
    M.StDef 1 (fun xs ↦ IsHS n (xs 0).1) := by
  refine StDef.congr (fun xs ↦ ?_) <| StDef.ex (StDef.ex
    (((isDef_isHSWitness hZF n).relabel ![1, 0]).and (StDef.of_mem 2 0)))
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun hHS ↦ ?_, fun ⟨T, S, hw, hxS⟩ ↦
    (isHSWitness_sound hZF n hw (xs 0).1 (hw.2.1 hxS)).mp hxS⟩
  obtain ⟨T, S, hw, hxT⟩ := exists_isHSWitness hZF n (xs 0).1 (xs 0).2
  exact ⟨T, S, hw, (isHSWitness_sound hZF n hw (xs 0).1 hxT).mpr hHS⟩

end Papers.arxiv_2309_11634
