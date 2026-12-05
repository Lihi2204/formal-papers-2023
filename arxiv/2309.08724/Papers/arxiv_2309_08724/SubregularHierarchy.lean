module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bianca Truthe, "Merging two Hierarchies of
   Internal Contextual Grammars with Subregular Selection", arXiv:2309.08724,
   https://arxiv.org/abs/2309.08724, DOI: https://doi.org/10.4204/EPTCS.388.12. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08724.Defs
public import PaperLib.Computability.Automata.Subregular.Separations
public import PaperLib.Computability.Automata.Subregular.ResourceSeparations

/-!
# Theorem 2.1: Complete Poset Structure of the Subregular Hierarchy (Figure 1)

This module formalizes Figure 1 and **Theorem 2.1** of `arXiv:2309.08724`
(`ic-hier-comp-rev.tex`, lines 348–468):

* `SubregEntry`: inductive enumeration of all entries in Figure 1
  (`\mathfrak{F} \cup \{\mathit{REG}\}`),
  mapping onto `{reg} ∪ LanguageFamily.subregularFamilies` via `SubregEntry.toFamily`.
* `Fig1Arrow`: the directed edges of Figure 1 (`ic-hier-comp-rev.tex`, lines 384–459).
* **Theorem 2.1 (`th_subreg_hier`)**:
  1. Every arrow `Fig1Arrow X Y` represents a strict inclusion `X.toFamily ⊂ Y.toFamily`.
  2. For any two entries `X, Y : SubregEntry`, `X.toFamily ⊆ Y.toFamily` holds if and only if
     `Relation.ReflTransGen Fig1Arrow X Y`.
  3. Any two entries `X, Y : SubregEntry` not connected by a directed path in either direction are
     incomparable (`LanguageFamily.Incomparable X.toFamily Y.toFamily`).
-/

public section

open scoped Computability
open PaperLib

namespace Papers.arxiv_2309_08724

/-- Entries of Figure 1 (`\mathfrak{F} \cup \{\mathit{REG}\}`, `ic-hier-comp-rev.tex`,
lines 336–383). Parametric families `rlV (k + 1)`, `rlP (k + 1)`, and `regZ (k + 1)` are indexed by
`k : ℕ` so that every constructor represents a family with parameter `n = k + 1 ≥ 1`. -/
inductive SubregEntry : Type
  | mon | fin | nil | comb | def_ | suf | ord | comm | circ | nc | ps | uf | reg
  | rlV (k : ℕ)
  | rlP (k : ℕ)
  | regZ (k : ℕ)
deriving DecidableEq, Repr

namespace SubregEntry

/-- Maps a Figure 1 node `SubregEntry` to its `LanguageFamily`. -/
@[expose] def toFamily : SubregEntry → LanguageFamily
  | .mon => .mon
  | .fin => .fin
  | .nil => .nil
  | .comb => .comb
  | .def_ => .def_
  | .suf => .suf
  | .ord => .ord
  | .comm => .comm
  | .circ => .circ
  | .nc => .nc
  | .ps => .ps
  | .uf => .uf
  | .reg => .reg
  | .rlV k => .rlV (k + 1)
  | .rlP k => .rlP (k + 1)
  | .regZ k => .regZ (k + 1)

/-- `SubregEntry.toFamily` surjects onto `{LanguageFamily.reg} ∪ LanguageFamily.subregularFamilies`.
-/
theorem range_toFamily :
    Set.range toFamily = {LanguageFamily.reg} ∪ LanguageFamily.subregularFamilies := by
  ext F
  rw [Set.mem_range, Set.mem_union, Set.mem_singleton_iff,
    LanguageFamily.mem_subregularFamilies_iff]
  constructor
  · rintro ⟨X, rfl⟩
    cases X with
    | reg => exact Or.inl rfl
    | fin => exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
    | mon => exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
    | nil => exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
    | comb => exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    | def_ =>
      exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    | suf =>
      exact Or.inr (Or.inl (Or.inl (Or.inl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    | ord =>
      exact Or.inr (Or.inl (Or.inl (Or.inl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
    | comm =>
      exact Or.inr (Or.inl (Or.inl (Or.inl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
    | circ =>
      exact Or.inr (Or.inl (Or.inl (Or.inl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
    | nc =>
      exact Or.inr (Or.inl (Or.inl (Or.inl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
    | ps =>
      exact Or.inr (Or.inl (Or.inl (Or.inl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
    | uf =>
      exact Or.inr (Or.inl (Or.inl (Or.inl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))))
    | rlV k => exact Or.inr (Or.inl (Or.inl (Or.inr ⟨k + 1, Nat.succ_pos k, rfl⟩)))
    | rlP k => exact Or.inr (Or.inl (Or.inr ⟨k + 1, Nat.succ_pos k, rfl⟩))
    | regZ k => exact Or.inr (Or.inr ⟨k + 1, Nat.succ_pos k, rfl⟩)
  · rintro (rfl | (((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
        ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩)
    · exact ⟨.reg, rfl⟩
    · exact ⟨.fin, rfl⟩
    · exact ⟨.mon, rfl⟩
    · exact ⟨.nil, rfl⟩
    · exact ⟨.comb, rfl⟩
    · exact ⟨.def_, rfl⟩
    · exact ⟨.suf, rfl⟩
    · exact ⟨.ord, rfl⟩
    · exact ⟨.comm, rfl⟩
    · exact ⟨.circ, rfl⟩
    · exact ⟨.nc, rfl⟩
    · exact ⟨.ps, rfl⟩
    · exact ⟨.uf, rfl⟩
    · exact ⟨.rlV (n - 1), by simp [toFamily, Nat.sub_add_cancel hn]⟩
    · exact ⟨.rlP (n - 1), by simp [toFamily, Nat.sub_add_cancel hn]⟩
    · exact ⟨.regZ (n - 1), by simp [toFamily, Nat.sub_add_cancel hn]⟩

end SubregEntry

/-- Directed arrows depicted in Figure 1 (`\label{fig-subreg-hier}`, `ic-hier-comp-rev.tex`,
lines 384–459). -/
inductive Fig1Arrow : SubregEntry → SubregEntry → Prop
  | fin_nil : Fig1Arrow .fin .nil
  | mon_regZ1 : Fig1Arrow .mon (.regZ 0)
  | regZ1_nil : Fig1Arrow (.regZ 0) .nil
  | regZ1_suf : Fig1Arrow (.regZ 0) .suf
  | regZ1_comm : Fig1Arrow (.regZ 0) .comm
  | regZ1_uf : Fig1Arrow (.regZ 0) .uf
  | regZ_succ (k : ℕ) : Fig1Arrow (.regZ k) (.regZ (k + 1))
  | rlP1_fin : Fig1Arrow (.rlP 0) .fin
  | rlP1_uf : Fig1Arrow (.rlP 0) .uf
  | rlV_succ (k : ℕ) : Fig1Arrow (.rlV k) (.rlV (k + 1))
  | rlV_reg (k : ℕ) : Fig1Arrow (.rlV k) .reg
  | regZ_rlV (k : ℕ) : Fig1Arrow (.regZ (k + 1)) (.rlV (k + 1))
  | regZ_reg (k : ℕ) : Fig1Arrow (.regZ (k + 1)) .reg
  | rlP_succ (k : ℕ) : Fig1Arrow (.rlP k) (.rlP (k + 1))
  | rlP_even_rlV (k : ℕ) : Fig1Arrow (.rlP (2 * k + 1)) (.rlV k)
  | rlP_reg (k : ℕ) : Fig1Arrow (.rlP k) .reg
  | nil_def : Fig1Arrow .nil .def_
  | nil_rlV1 : Fig1Arrow .nil (.rlV 0)
  | comb_def : Fig1Arrow .comb .def_
  | comb_rlV1 : Fig1Arrow .comb (.rlV 0)
  | comb_regZ2 : Fig1Arrow .comb (.regZ 1)
  | ord_nc : Fig1Arrow .ord .nc
  | def_ord : Fig1Arrow .def_ .ord
  | def_rlV2 : Fig1Arrow .def_ (.rlV 1)
  | nc_ps : Fig1Arrow .nc .ps
  | ps_reg : Fig1Arrow .ps .reg
  | suf_ps : Fig1Arrow .suf .ps
  | comm_circ : Fig1Arrow .comm .circ
  | circ_reg : Fig1Arrow .circ .reg
  | uf_reg : Fig1Arrow .uf .reg

section Fig1Proofs

/-- Every arrow in Figure 1 is a valid inclusion `X.toFamily ⊆ Y.toFamily`. -/
theorem Fig1Arrow.subset {X Y : SubregEntry} (h : Fig1Arrow X Y) :
    X.toFamily ⊆ Y.toFamily := by
  cases h with
  | fin_nil => intro _ _ _ hL; exact Language.IsNilpotent.of_finite hL
  | mon_regZ1 => intro _ _ _ hL; exact hL.hasDFAStateBound_one
  | regZ1_nil => intro _ _ _ hL; exact hL.isNilpotent_of_le_one
  | regZ1_suf => intro _ _ _ hL; exact ⟨hL.isRegular, hL.isSuffixClosed_of_le_one⟩
  | regZ1_comm => intro _ _ _ hL; exact ⟨hL.isRegular, hL.isCommutative_of_le_one⟩
  | regZ1_uf => intro _ _ _ hL; exact hL.isUnionFree_of_le_one
  | regZ_succ k => intro _ _ _ hL; exact hL.mono (Nat.le_succ _)
  | rlP1_fin => intro _ _ _ hL; exact hL.finite_of_le_one
  | rlP1_uf => intro _ _ _ hL; exact hL.isUnionFree_of_le_one
  | rlV_succ k => intro _ _ _ hL; exact hL.mono (Nat.le_succ _)
  | rlV_reg k => intro _ _ _ hL; exact hL.isRegular
  | regZ_rlV k => intro _ _ _ hL; exact hL.hasRightLinearVarBound
  | regZ_reg k => intro _ _ _ hL; exact hL.isRegular
  | rlP_succ k => intro _ _ _ hL; exact hL.mono (Nat.le_succ _)
  | rlP_even_rlV k =>
    intro _ _ _ hL
    change Language.HasRightLinearRuleBound (2 * k + 1 + 1) _ at hL
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) from by omega] at hL
    exact hL.hasRightLinearVarBound_of_two_mul (Nat.succ_pos k)
  | rlP_reg k => intro _ _ _ hL; exact hL.isRegular
  | nil_def => intro _ _ _ hL; exact hL.isDefinite
  | nil_rlV1 => intro _ _ _ hL; exact hL.hasRightLinearVarBound_one
  | comb_def => intro _ _ _ hL; exact hL.isDefinite
  | comb_rlV1 => intro _ _ _ hL; exact hL.hasRightLinearVarBound_one
  | comb_regZ2 => intro _ _ _ hL; exact hL.hasDFAStateBound_two
  | ord_nc => intro _ _ _ hL; exact ⟨hL.isRegular, hL.isNonCounting⟩
  | def_ord => intro _ _ _ hL; exact hL.isOrdered
  | def_rlV2 => intro _ _ _ hL; exact hL.hasRightLinearVarBound_two
  | nc_ps => intro _ _ _ ⟨hreg, hnc⟩; exact ⟨hreg, hnc.isPowerSeparating⟩
  | ps_reg => intro _ _ _ hL; exact hL.1
  | suf_ps => intro _ _ _ ⟨hreg, hsuf⟩; exact ⟨hreg, hsuf.isPowerSeparating_of_isRegular hreg⟩
  | comm_circ => intro _ _ _ ⟨hreg, hcomm⟩; exact ⟨hreg, hcomm.isCircular⟩
  | circ_reg => intro _ _ _ hL; exact hL.1
  | uf_reg => intro _ _ _ hL; exact hL.isRegular

/-- Reflexive-transitive paths in Figure 1 imply family inclusion. -/
theorem subset_of_fig1Path {X Y : SubregEntry} (h : Relation.ReflTransGen Fig1Arrow X Y) :
    X.toFamily ⊆ Y.toFamily := by
  induction h with
  | refl => exact LanguageFamily.Subset.refl _
  | tail _ hedge ih => exact LanguageFamily.Subset.trans ih hedge.subset

private lemma fig1Path_rlV_le {a b : ℕ} (h : a ≤ b) :
    Relation.ReflTransGen Fig1Arrow (.rlV a) (.rlV b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact .refl
  | succ d ih => exact ih.tail (.rlV_succ (a + d))

private lemma fig1Path_rlP_le {a b : ℕ} (h : a ≤ b) :
    Relation.ReflTransGen Fig1Arrow (.rlP a) (.rlP b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact .refl
  | succ d ih => exact ih.tail (.rlP_succ (a + d))

private lemma fig1Path_regZ_le {a b : ℕ} (h : a ≤ b) :
    Relation.ReflTransGen Fig1Arrow (.regZ a) (.regZ b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact .refl
  | succ d ih => exact ih.tail (.regZ_succ (a + d))

private lemma fig1Path_regZ_rlV (k : ℕ) :
    Relation.ReflTransGen Fig1Arrow (.regZ k) (.rlV k) := by
  cases k with
  | zero => exact (Relation.ReflTransGen.single .regZ1_nil).tail .nil_rlV1
  | succ k' => exact .single (.regZ_rlV k')

private lemma fig1Path_rlP_rlV {p v : ℕ} (h : p ≤ 2 * v + 1) :
    Relation.ReflTransGen Fig1Arrow (.rlP p) (.rlV v) :=
  (fig1Path_rlP_le h).tail (.rlP_even_rlV v)

private lemma fig1Path_to_reg (X : SubregEntry) :
    Relation.ReflTransGen Fig1Arrow X .reg := by
  cases X with
  | reg => exact .refl
  | ps => exact .single .ps_reg
  | nc => exact (Relation.ReflTransGen.single .nc_ps).tail .ps_reg
  | ord => exact ((Relation.ReflTransGen.single .ord_nc).tail .nc_ps).tail .ps_reg
  | def_ =>
    exact (((Relation.ReflTransGen.single .def_ord).tail .ord_nc).tail .nc_ps).tail .ps_reg
  | nil => exact (Relation.ReflTransGen.single .nil_rlV1).tail (.rlV_reg 0)
  | fin => exact ((Relation.ReflTransGen.single .fin_nil).tail .nil_rlV1).tail (.rlV_reg 0)
  | comb => exact (Relation.ReflTransGen.single .comb_rlV1).tail (.rlV_reg 0)
  | mon =>
    exact ((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_uf).tail .uf_reg
  | suf => exact (Relation.ReflTransGen.single .suf_ps).tail .ps_reg
  | comm => exact (Relation.ReflTransGen.single .comm_circ).tail .circ_reg
  | circ => exact .single .circ_reg
  | uf => exact .single .uf_reg
  | rlV k => exact .single (.rlV_reg k)
  | rlP k => exact .single (.rlP_reg k)
  | regZ k =>
    cases k with
    | zero => exact (Relation.ReflTransGen.single .regZ1_uf).tail .uf_reg
    | succ k' => exact .single (.regZ_reg k')

-- Base non-inclusions among families in Figure 1

private lemma not_mon_subset_fin : ¬ LanguageFamily.mon ⊆ .fin := by
  intro h
  have hfin : (⊤ : Set (List Unit)).Finite := h Unit ⊤ Language.isMonoidal_top
  have hinj : Function.Injective (fun n : ℕ ↦ List.replicate n ()) := fun a b hab ↦ by
    simpa using congrArg List.length hab
  exact Set.infinite_range_of_injective hinj (hfin.subset fun _ _ ↦ trivial)

private lemma not_mon_subset_comb : ¬ LanguageFamily.mon ⊆ .comb := by
  intro h
  exact (h Unit ⊤ Language.isMonoidal_top).nil_notMem trivial

private lemma not_mon_subset_rlP (k : ℕ) : ¬ LanguageFamily.mon ⊆ .rlP (k + 1) := by
  intro h
  have hrlP : Language.HasRightLinearRuleBound (k + 1) (⊤ : Language (Fin (k + 1))) :=
    h (Fin (k + 1)) ⊤ Language.isMonoidal_top
  have hle := hrlP.card_first_letters_add_one_le trivial Finset.univ fun c _ ↦ ⟨[], trivial⟩
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma not_regZ1_subset_mon : ¬ LanguageFamily.regZ 1 ⊆ .mon := by
  intro h
  have h0 : Language.HasDFAStateBound 1 (0 : Language Unit) :=
    Language.hasDFAStateBound_iff.mpr
      ⟨Unit, inferInstance, ⟨fun _ _ ↦ (), (), ∅⟩, Fintype.card_unit.le, rfl⟩
  have hmon : (0 : Language Unit) = ⊤ := h Unit 0 h0
  have hmem : ([] : List Unit) ∈ (0 : Language Unit) := by rw [hmon]; trivial
  exact Language.notMem_zero [] hmem

private lemma not_rlP1_subset_regZ (k : ℕ) : ¬ LanguageFamily.rlP 1 ⊆ .regZ (k + 1) := by
  intro h
  obtain ⟨L, h1, h2⟩ := Language.exists_rlP_one_not_regZ (k + 1)
  exact h2 (h Unit L h1)

private lemma not_rlP1_subset_comb : ¬ LanguageFamily.rlP 1 ⊆ .comb := by
  intro h
  have h1 := Language.HasRightLinearRuleBound.of_singleton ([] : List Unit)
  exact (h Unit {[]} h1).nil_notMem rfl

private lemma not_rlP1_subset_suf : ¬ LanguageFamily.rlP 1 ⊆ .suf := by
  intro h
  have h1 := Language.HasRightLinearRuleBound.of_singleton ([()] : List Unit)
  have hsuf := (h Unit {[()]} h1).2 [()] [] rfl
  cases hsuf

private lemma not_rlP1_subset_circ : ¬ LanguageFamily.rlP 1 ⊆ .circ := by
  intro h
  have h1 := Language.HasRightLinearRuleBound.of_singleton [false, true]
  have hcirc := (h Bool {[false, true]} h1).2 [false] [true] rfl
  cases hcirc

private lemma not_fin_subset_rlP (k : ℕ) : ¬ LanguageFamily.fin ⊆ .rlP (k + 1) := by
  intro h
  obtain ⟨L, hfin, _, hn⟩ := Language.exists_fin_not_rlP (k + 1)
  exact hn (h (Fin (k + 2)) L hfin)

private lemma not_fin_subset_uf : ¬ LanguageFamily.fin ⊆ .uf := by
  intro h
  let L : Language Bool := ({[false], [true]} : Set (List Bool))
  have hfin : (L : Set (List Bool)).Finite := (Set.finite_singleton [true]).insert [false]
  have hsub := (h Bool L hfin).subsingleton_of_finite hfin
  have heq : ([false] : List Bool) = [true] := hsub (by simp [L]) (by simp [L])
  cases heq

private lemma not_comb_subset_nil : ¬ LanguageFamily.comb ⊆ .nil := by
  intro h
  obtain ⟨L, hc, hnil, _, _⟩ := Language.exists_comb_not_nil_suf_circ
  exact hnil (h Bool L hc)

private lemma not_comb_subset_suf : ¬ LanguageFamily.comb ⊆ .suf := by
  intro h
  obtain ⟨L, hc, _, hsuf, _⟩ := Language.exists_comb_not_nil_suf_circ
  exact hsuf (h Bool L hc).2

private lemma not_comb_subset_circ : ¬ LanguageFamily.comb ⊆ .circ := by
  intro h
  obtain ⟨L, hc, _, _, hcirc⟩ := Language.exists_comb_not_nil_suf_circ
  exact hcirc (h Bool L hc).2

private lemma not_comb_subset_uf : ¬ LanguageFamily.comb ⊆ .uf := by
  intro h
  obtain ⟨L, hc, huf⟩ := Language.exists_comb_not_uf
  exact huf (h Bool L hc)

private lemma not_comb_subset_rlP (k : ℕ) : ¬ LanguageFamily.comb ⊆ .rlP (k + 1) := by
  intro h
  obtain ⟨L, hc, hrlP⟩ := Language.exists_comb_not_rlP (k + 1)
  exact hrlP (h (Fin (k + 2)) L hc)

private lemma not_def_subset_rlV1 : ¬ LanguageFamily.def_ ⊆ .rlV 1 := by
  intro h
  obtain ⟨L, hd, hv⟩ := Language.exists_def_not_rlV_one
  exact hv (h Bool L hd)

private lemma not_ord_subset_def : ¬ LanguageFamily.ord ⊆ .def_ := by
  intro h
  obtain ⟨L, ho, hd⟩ := Language.exists_ord_not_def
  exact hd (h Bool L ho)

private lemma not_nc_subset_ord : ¬ LanguageFamily.nc ⊆ .ord := by
  intro h
  obtain ⟨L, hr, hnc, ho⟩ := Language.exists_nc_not_ord
  exact ho (h Bool L ⟨hr, hnc⟩)

private lemma not_ps_subset_nc : ¬ LanguageFamily.ps ⊆ .nc := by
  intro h
  obtain ⟨L, hr, hps, hnc⟩ := Language.exists_ps_not_nc
  exact hnc (h Bool L ⟨hr, hps⟩).2

private lemma not_suf_subset_nc : ¬ LanguageFamily.suf ⊆ .nc := by
  intro h
  obtain ⟨L, hr, hsuf, hnc⟩ := Language.exists_suf_not_nc
  exact hnc (h Bool L ⟨hr, hsuf⟩).2

private lemma not_suf_subset_circ : ¬ LanguageFamily.suf ⊆ .circ := by
  intro h
  obtain ⟨L, hr, hsuf, hcirc⟩ := Language.exists_suf_not_circ
  exact hcirc (h Bool L ⟨hr, hsuf⟩).2

private lemma not_suf_subset_uf : ¬ LanguageFamily.suf ⊆ .uf := by
  intro h
  let L : Language Unit := ({[], [()]} : Set (List Unit))
  have hfin : (L : Set (List Unit)).Finite := (Set.finite_singleton [()]).insert []
  have hsuf : Language.IsSuffixClosed L := by
    intro x y hxy
    rcases hxy with h0 | h1
    · obtain ⟨_, rfl⟩ := List.append_eq_nil_iff.mp h0; exact Or.inl rfl
    · rcases x with _ | ⟨_, _ | _⟩
      · exact Or.inr (by simpa using h1)
      · cases h1; exact Or.inl rfl
      · cases h1
  have huf := h Unit L ⟨(Language.HasRightLinearVarBound.of_finite hfin).isRegular, hsuf⟩
  have heq : ([] : List Unit) = [()] :=
    (huf.subsingleton_of_finite hfin) (Or.inl rfl) (Or.inr rfl)
  cases heq

private lemma not_comm_subset_uf : ¬ LanguageFamily.comm ⊆ .uf := by
  intro h
  let L : Language Unit := ({[], [()]} : Set (List Unit))
  have hfin : (L : Set (List Unit)).Finite := (Set.finite_singleton [()]).insert []
  have hcomm : Language.IsCommutative L := by
    intro x y hx hp
    rcases hx with rfl | rfl
    · exact Or.inl (List.perm_nil.mp hp.symm)
    · exact Or.inr (List.perm_singleton.mp hp.symm)
  have huf := h Unit L ⟨(Language.HasRightLinearVarBound.of_finite hfin).isRegular, hcomm⟩
  have heq : ([] : List Unit) = [()] :=
    (huf.subsingleton_of_finite hfin) (Or.inl rfl) (Or.inr rfl)
  cases heq

private lemma not_circ_subset_comm : ¬ LanguageFamily.circ ⊆ .comm := by
  intro h
  obtain ⟨L, hr, hc, hcm⟩ := Language.exists_circ_not_comm
  exact hcm (h (Fin 3) L ⟨hr, hc⟩).2

private lemma not_ord_comm_suf_subset_rlV (k : ℕ) :
    ¬ LanguageFamily.ord ⊆ .rlV (k + 1) ∧
    ¬ LanguageFamily.comm ⊆ .rlV (k + 1) ∧
    ¬ LanguageFamily.suf ⊆ .rlV (k + 1) := by
  obtain ⟨L, hord, hcomm, hsuf, hnotV⟩ := Language.exists_ord_comm_suf_not_rlV (Nat.succ_pos k)
  exact ⟨fun h ↦ hnotV (h Bool L hord),
         fun h ↦ hnotV (h Bool L ⟨hord.isRegular, hcomm⟩),
         fun h ↦ hnotV (h Bool L ⟨hord.isRegular, hsuf⟩)⟩

private lemma not_uf_subset_rlV (k : ℕ) : ¬ LanguageFamily.uf ⊆ .rlV (k + 1) := by
  intro h
  obtain ⟨L, huf, _, _, hnotV⟩ := Language.exists_uf_ord_comm_not_rlV (Nat.succ_pos k)
  exact hnotV (h Bool L huf)

private lemma not_even_len_subset_ps :
    ¬ LanguageFamily.rlP 2 ⊆ .ps ∧
    ¬ LanguageFamily.regZ 2 ⊆ .ps ∧
    ¬ LanguageFamily.uf ⊆ .ps ∧
    ¬ LanguageFamily.comm ⊆ .ps := by
  obtain ⟨L, hrlP, hdfa, huf, hcomm, hnps⟩ := Language.exists_even_length_separations
  exact ⟨fun h ↦ hnps (h Unit L hrlP).2,
         fun h ↦ hnps (h Unit L hdfa).2,
         fun h ↦ hnps (h Unit L huf).2,
         fun h ↦ hnps (h Unit L ⟨hdfa.isRegular, hcomm⟩).2⟩

private lemma not_rlP2_subset_uf : ¬ LanguageFamily.rlP 2 ⊆ .uf := by
  intro h
  let S : Finset (List Bool) := {[false], [true]}
  let L : Language Bool := (S : Set (List Bool))
  have hfin : (L : Set (List Bool)).Finite := S.finite_toSet
  have hcard : hfin.toFinset.card ≤ 2 :=
    (Finset.card_le_card fun x hx ↦ by simpa [L] using hfin.mem_toFinset.mp hx).trans
      (Finset.card_insert_le _ _)
  have hrlP : Language.HasRightLinearRuleBound 2 L :=
    Language.HasRightLinearRuleBound.of_finite_card_le hfin hcard
  have heq : ([false] : List Bool) = [true] :=
    ((h Bool L hrlP).subsingleton_of_finite hfin) (by simp [L, S]) (by simp [L, S])
  cases heq

/-- Decision-ready characterization of `Relation.ReflTransGen Fig1Arrow X Y`. -/
private def fig1Le : SubregEntry → SubregEntry → Prop
  | _, .reg => True
  | .mon, .mon | .mon, .nil | .mon, .def_ | .mon, .ord | .mon, .nc | .mon, .ps
  | .mon, .suf | .mon, .comm | .mon, .circ | .mon, .uf
  | .mon, .regZ _ | .mon, .rlV _ => True
  | .regZ 0, .nil | .regZ 0, .def_ | .regZ 0, .ord | .regZ 0, .nc | .regZ 0, .ps
  | .regZ 0, .suf | .regZ 0, .comm | .regZ 0, .circ | .regZ 0, .uf
  | .regZ 0, .regZ _ | .regZ 0, .rlV _ => True
  | .rlP 0, .fin | .rlP 0, .nil | .rlP 0, .def_ | .rlP 0, .ord | .rlP 0, .nc | .rlP 0, .ps
  | .rlP 0, .uf | .rlP 0, .rlP _ | .rlP 0, .rlV _ => True
  | .fin, .fin | .fin, .nil | .fin, .def_ | .fin, .ord | .fin, .nc | .fin, .ps
  | .fin, .rlV _ => True
  | .nil, .nil | .nil, .def_ | .nil, .ord | .nil, .nc | .nil, .ps | .nil, .rlV _ => True
  | .comb, .comb | .comb, .def_ | .comb, .ord | .comb, .nc | .comb, .ps
  | .comb, .rlV _ | .comb, .regZ (_ + 1) => True
  | .def_, .def_ | .def_, .ord | .def_, .nc | .def_, .ps | .def_, .rlV (_ + 1) => True
  | .ord, .ord | .ord, .nc | .ord, .ps => True
  | .nc, .nc | .nc, .ps => True
  | .ps, .ps => True
  | .suf, .suf | .suf, .ps => True
  | .comm, .comm | .comm, .circ => True
  | .circ, .circ => True
  | .uf, .uf => True
  | .regZ (m + 1), .regZ k => m + 1 ≤ k
  | .regZ (m + 1), .rlV k => m + 1 ≤ k
  | .rlP (m + 1), .rlP k => m + 1 ≤ k
  | .rlP (m + 1), .rlV k => m + 1 ≤ 2 * k + 1
  | .rlV m, .rlV k => m ≤ k
  | _, _ => False

private lemma fig1Path_of_fig1Le {X Y : SubregEntry} (h : fig1Le X Y) :
    Relation.ReflTransGen Fig1Arrow X Y := by
  cases Y with
  | reg => exact fig1Path_to_reg X
  | mon => cases X with | mon => exact .refl | _ => cases h
  | fin =>
    cases X with
    | fin => exact .refl
    | rlP m => cases m with | zero => exact .single .rlP1_fin | succ _ => cases h
    | _ => cases h
  | comb => cases X with | comb => exact .refl | _ => cases h
  | nil =>
    cases X with
    | mon => exact (Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_nil
    | fin => exact .single .fin_nil
    | nil => exact .refl
    | regZ m => cases m with | zero => exact .single .regZ1_nil | succ _ => cases h
    | rlP m =>
      cases m with
      | zero => exact (Relation.ReflTransGen.single .rlP1_fin).tail .fin_nil
      | succ _ => cases h
    | _ => cases h
  | def_ =>
    cases X with
    | mon => exact ((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_nil).tail .nil_def
    | fin => exact (Relation.ReflTransGen.single .fin_nil).tail .nil_def
    | nil => exact .single .nil_def
    | comb => exact .single .comb_def
    | def_ => exact .refl
    | regZ m =>
      cases m with
      | zero => exact (Relation.ReflTransGen.single .regZ1_nil).tail .nil_def
      | succ _ => cases h
    | rlP m =>
      cases m with
      | zero => exact ((Relation.ReflTransGen.single .rlP1_fin).tail .fin_nil).tail .nil_def
      | succ _ => cases h
    | _ => cases h
  | ord =>
    cases X with
    | ord => exact .refl
    | def_ => exact .single .def_ord
    | comb => exact (Relation.ReflTransGen.single .comb_def).tail .def_ord
    | nil => exact (Relation.ReflTransGen.single .nil_def).tail .def_ord
    | fin => exact ((Relation.ReflTransGen.single .fin_nil).tail .nil_def).tail .def_ord
    | mon =>
      exact (((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_nil).tail .nil_def).tail
        .def_ord
    | regZ m =>
      cases m with
      | zero => exact ((Relation.ReflTransGen.single .regZ1_nil).tail .nil_def).tail .def_ord
      | succ _ => cases h
    | rlP m =>
      cases m with
      | zero =>
        exact (((Relation.ReflTransGen.single .rlP1_fin).tail .fin_nil).tail .nil_def).tail
          .def_ord
      | succ _ => cases h
    | _ => cases h
  | nc =>
    cases X with
    | nc => exact .refl
    | ord => exact .single .ord_nc
    | def_ => exact (Relation.ReflTransGen.single .def_ord).tail .ord_nc
    | comb => exact ((Relation.ReflTransGen.single .comb_def).tail .def_ord).tail .ord_nc
    | nil => exact ((Relation.ReflTransGen.single .nil_def).tail .def_ord).tail .ord_nc
    | fin =>
      exact (((Relation.ReflTransGen.single .fin_nil).tail .nil_def).tail .def_ord).tail .ord_nc
    | mon =>
      exact ((((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_nil).tail .nil_def).tail
        .def_ord).tail .ord_nc
    | regZ m =>
      cases m with
      | zero =>
        exact (((Relation.ReflTransGen.single .regZ1_nil).tail .nil_def).tail .def_ord).tail
          .ord_nc
      | succ _ => cases h
    | rlP m =>
      cases m with
      | zero =>
        exact ((((Relation.ReflTransGen.single .rlP1_fin).tail .fin_nil).tail .nil_def).tail
          .def_ord).tail .ord_nc
      | succ _ => cases h
    | _ => cases h
  | ps =>
    cases X with
    | ps => exact .refl
    | suf => exact .single .suf_ps
    | nc => exact .single .nc_ps
    | ord => exact (Relation.ReflTransGen.single .ord_nc).tail .nc_ps
    | def_ => exact ((Relation.ReflTransGen.single .def_ord).tail .ord_nc).tail .nc_ps
    | comb =>
      exact (((Relation.ReflTransGen.single .comb_def).tail .def_ord).tail .ord_nc).tail .nc_ps
    | nil =>
      exact (((Relation.ReflTransGen.single .nil_def).tail .def_ord).tail .ord_nc).tail .nc_ps
    | fin =>
      exact ((((Relation.ReflTransGen.single .fin_nil).tail .nil_def).tail .def_ord).tail
        .ord_nc).tail .nc_ps
    | mon =>
      exact ((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_suf).tail .suf_ps
    | regZ m =>
      cases m with
      | zero => exact (Relation.ReflTransGen.single .regZ1_suf).tail .suf_ps
      | succ _ => cases h
    | rlP m =>
      cases m with
      | zero =>
        exact (((((Relation.ReflTransGen.single .rlP1_fin).tail .fin_nil).tail .nil_def).tail
          .def_ord).tail .ord_nc).tail .nc_ps
      | succ _ => cases h
    | _ => cases h
  | suf =>
    cases X with
    | suf => exact .refl
    | mon => exact (Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_suf
    | regZ m => cases m with | zero => exact .single .regZ1_suf | succ _ => cases h
    | _ => cases h
  | comm =>
    cases X with
    | comm => exact .refl
    | mon => exact (Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_comm
    | regZ m => cases m with | zero => exact .single .regZ1_comm | succ _ => cases h
    | _ => cases h
  | circ =>
    cases X with
    | circ => exact .refl
    | comm => exact .single .comm_circ
    | mon =>
      exact ((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_comm).tail .comm_circ
    | regZ m =>
      cases m with
      | zero => exact (Relation.ReflTransGen.single .regZ1_comm).tail .comm_circ
      | succ _ => cases h
    | _ => cases h
  | uf =>
    cases X with
    | uf => exact .refl
    | mon => exact (Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_uf
    | regZ m => cases m with | zero => exact .single .regZ1_uf | succ _ => cases h
    | rlP m => cases m with | zero => exact .single .rlP1_uf | succ _ => cases h
    | _ => cases h
  | rlV k =>
    cases X with
    | rlV m => exact fig1Path_rlV_le h
    | regZ m =>
      cases m with
      | zero => exact (fig1Path_regZ_rlV 0).trans (fig1Path_rlV_le (Nat.zero_le k))
      | succ m' => exact (fig1Path_regZ_le h).trans (fig1Path_regZ_rlV k)
    | rlP m =>
      cases m with
      | zero =>
        exact (((Relation.ReflTransGen.single .rlP1_fin).tail .fin_nil).tail .nil_rlV1).trans
          (fig1Path_rlV_le (Nat.zero_le k))
      | succ m' => exact fig1Path_rlP_rlV h
    | mon =>
      exact (((Relation.ReflTransGen.single .mon_regZ1).tail .regZ1_nil).tail .nil_rlV1).trans
        (fig1Path_rlV_le (Nat.zero_le k))
    | fin =>
      exact ((Relation.ReflTransGen.single .fin_nil).tail .nil_rlV1).trans
        (fig1Path_rlV_le (Nat.zero_le k))
    | nil =>
      exact (Relation.ReflTransGen.single .nil_rlV1).trans (fig1Path_rlV_le (Nat.zero_le k))
    | comb =>
      exact (Relation.ReflTransGen.single .comb_rlV1).trans (fig1Path_rlV_le (Nat.zero_le k))
    | def_ =>
      cases k with
      | zero => cases h
      | succ k' =>
        exact (Relation.ReflTransGen.single .def_rlV2).trans
          (fig1Path_rlV_le (Nat.succ_le_succ (Nat.zero_le k')))
    | _ => cases h
  | rlP k =>
    cases X with
    | rlP m =>
      cases m with
      | zero => exact fig1Path_rlP_le (Nat.zero_le k)
      | succ m' => exact fig1Path_rlP_le h
    | _ => cases h
  | regZ k =>
    cases X with
    | mon =>
      exact (Relation.ReflTransGen.single .mon_regZ1).trans (fig1Path_regZ_le (Nat.zero_le k))
    | regZ m =>
      cases m with
      | zero => exact fig1Path_regZ_le (Nat.zero_le k)
      | succ m' => exact fig1Path_regZ_le h
    | comb =>
      cases k with
      | zero => cases h
      | succ k' =>
        exact (Relation.ReflTransGen.single .comb_regZ2).trans
          (fig1Path_regZ_le (Nat.succ_le_succ (Nat.zero_le k')))
    | _ => cases h

/-- Helper: if `X.toFamily ⊆ .rlV k` fails for some `k`, then `X.toFamily ⊆ Y.toFamily` fails for
every `Y` that embeds into some `.rlV k` (`∀ k, ¬ X ⊆ rlV k` blocks `rlV`, `regZ`, `rlP`, `def_`,
`comb`, `nil`, `fin`, `mon`). -/
private def subregRank : SubregEntry → ℕ
  | .fin => 0
  | .nil => 1
  | .def_ => 2
  | .ord => 3
  | .nc => 4
  | .ps => 5
  | .comm => 0
  | .circ => 1
  | _ => 0

private lemma hsub {A B : SubregEntry} (h : fig1Le A B) : A.toFamily ⊆ B.toFamily :=
  subset_of_fig1Path (fig1Path_of_fig1Le h)

private lemma fig1Le_of_subset {X Y : SubregEntry} (hXY : X.toFamily ⊆ Y.toFamily) :
    fig1Le X Y :=
  match X, Y, hXY with
  | .mon, Y, hXY => by
    cases Y with
    | fin => exact absurd hXY not_mon_subset_fin
    | comb => exact absurd hXY not_mon_subset_comb
    | rlP k => exact absurd hXY (not_mon_subset_rlP k)
    | _ => trivial
  | .fin, Y, hXY => by
    have hP1 : SubregEntry.toFamily (.rlP 0) ⊆ SubregEntry.toFamily .fin := hsub (A :=
      .rlP 0) trivial
    cases Y with
    | mon =>
      exact absurd (LanguageFamily.Subset.trans hP1
        (LanguageFamily.Subset.trans hXY (hsub (B := .regZ 0) trivial))) (not_rlP1_subset_regZ 0)
    | regZ k => exact absurd (LanguageFamily.Subset.trans hP1 hXY) (not_rlP1_subset_regZ k)
    | comb => exact absurd (LanguageFamily.Subset.trans hP1 hXY) not_rlP1_subset_comb
    | suf => exact absurd (LanguageFamily.Subset.trans hP1 hXY) not_rlP1_subset_suf
    | comm =>
      exact absurd (LanguageFamily.Subset.trans hP1
        (LanguageFamily.Subset.trans hXY (hsub (B := .circ) trivial))) not_rlP1_subset_circ
    | circ => exact absurd (LanguageFamily.Subset.trans hP1 hXY) not_rlP1_subset_circ
    | uf => exact absurd hXY not_fin_subset_uf
    | rlP k => exact absurd hXY (not_fin_subset_rlP k)
    | _ => trivial
  | .nil, Y, hXY => by
    have hF : SubregEntry.toFamily .fin ⊆ SubregEntry.toFamily .nil := hsub (A := .fin) trivial
    have hM : SubregEntry.toFamily .mon ⊆ SubregEntry.toFamily .nil := hsub (A := .mon) trivial
    cases Y with
    | fin => exact absurd (LanguageFamily.Subset.trans hM hXY) not_mon_subset_fin
    | mon | regZ _ | comb | suf | comm | circ | uf | rlP _ =>
      exact False.elim (fig1Le_of_subset (LanguageFamily.Subset.trans hF hXY))
    | _ => trivial
  | .comb, Y, hXY => by
    cases Y with
    | mon => exact absurd (LanguageFamily.Subset.trans hXY (hsub (B :=
      .nil) trivial)) not_comb_subset_nil
    | fin => exact absurd (LanguageFamily.Subset.trans hXY (hsub (B :=
      .nil) trivial)) not_comb_subset_nil
    | nil => exact absurd hXY not_comb_subset_nil
    | regZ k =>
      cases k with
      | zero => exact absurd (LanguageFamily.Subset.trans hXY (hsub (B :=
        .nil) trivial)) not_comb_subset_nil
      | succ _ => trivial
    | suf => exact absurd hXY not_comb_subset_suf
    | comm => exact absurd (LanguageFamily.Subset.trans hXY (hsub (B :=
      .circ) trivial)) not_comb_subset_circ
    | circ => exact absurd hXY not_comb_subset_circ
    | uf => exact absurd hXY not_comb_subset_uf
    | rlP k => exact absurd hXY (not_comb_subset_rlP k)
    | _ => trivial
  | .def_, Y, hXY => by
    have hN : SubregEntry.toFamily .nil ⊆ SubregEntry.toFamily .def_ := hsub (A := .nil) trivial
    have hC : SubregEntry.toFamily .comb ⊆ SubregEntry.toFamily .def_ := hsub (A := .comb) trivial
    cases Y with
    | nil => exact absurd (LanguageFamily.Subset.trans hC hXY) not_comb_subset_nil
    | comb => exact absurd (LanguageFamily.Subset.trans (hsub (A :=
      .mon) (B := .def_) trivial) hXY) not_mon_subset_comb
    | rlV k =>
      cases k with
      | zero => exact absurd hXY not_def_subset_rlV1
      | succ _ => trivial
    | mon | fin | suf | comm | circ | uf | regZ _ | rlP _ =>
      exact False.elim (fig1Le_of_subset (LanguageFamily.Subset.trans hN hXY))
    | _ => trivial
  | .ord, Y, hXY => by
    cases Y with
    | ord | nc | ps | reg => trivial
    | def_ => exact absurd hXY not_ord_subset_def
    | nil | fin | comb =>
      exact absurd (LanguageFamily.Subset.trans hXY (hsub (B := .def_) trivial)) not_ord_subset_def
    | mon =>
      exact absurd (LanguageFamily.Subset.trans hXY (hsub (B := .def_) trivial)) not_ord_subset_def
    | suf =>
      exact absurd (LanguageFamily.Subset.trans (hsub (A := .comb) (B := .ord) trivial) hXY)
        not_comb_subset_suf
    | comm | circ =>
      exact absurd (LanguageFamily.Subset.trans (hsub (A := .comb) (B := .ord) trivial)
        (LanguageFamily.Subset.trans hXY (hsub (B := .circ) trivial)))
        not_comb_subset_circ
    | uf =>
      exact absurd (LanguageFamily.Subset.trans (hsub (A := .comb) (B := .ord) trivial) hXY)
        not_comb_subset_uf
    | rlV k => exact absurd hXY (not_ord_comm_suf_subset_rlV k).1
    | regZ k =>
      exact absurd (LanguageFamily.Subset.trans hXY (subset_of_fig1Path (fig1Path_regZ_rlV k)))
        (not_ord_comm_suf_subset_rlV k).1
    | rlP k =>
      exact absurd (LanguageFamily.Subset.trans hXY (subset_of_fig1Path (fig1Path_rlP_rlV (p :=
        k) (v := k) (by omega))))
        (not_ord_comm_suf_subset_rlV k).1
  | .nc, Y, hXY => by
    have hO : SubregEntry.toFamily .ord ⊆ SubregEntry.toFamily .nc := hsub (A := .ord) trivial
    cases Y with
    | nc | ps | reg => trivial
    | ord => exact absurd hXY not_nc_subset_ord
    | _ => exact False.elim (fig1Le_of_subset (LanguageFamily.Subset.trans hO hXY))
  | .ps, Y, hXY => by
    have hN : SubregEntry.toFamily .nc ⊆ SubregEntry.toFamily .ps := hsub (A := .nc) trivial
    cases Y with
    | ps | reg => trivial
    | nc => exact absurd hXY not_ps_subset_nc
    | _ => exact False.elim (fig1Le_of_subset (LanguageFamily.Subset.trans hN hXY))
  | .suf, Y, hXY => by
    cases Y with
    | suf | ps | reg => trivial
    | nc => exact absurd hXY not_suf_subset_nc
    | ord | def_ | nil | fin | comb | mon =>
      exact absurd (LanguageFamily.Subset.trans hXY (hsub (B := .nc) trivial)) not_suf_subset_nc
    | circ => exact absurd hXY not_suf_subset_circ
    | comm => exact absurd (LanguageFamily.Subset.trans hXY (hsub (B :=
      .circ) trivial)) not_suf_subset_circ
    | uf => exact absurd hXY not_suf_subset_uf
    | rlV k => exact absurd hXY (not_ord_comm_suf_subset_rlV k).2.2
    | regZ k =>
      exact absurd (LanguageFamily.Subset.trans hXY (subset_of_fig1Path (fig1Path_regZ_rlV k)))
        (not_ord_comm_suf_subset_rlV k).2.2
    | rlP k =>
      exact absurd (LanguageFamily.Subset.trans hXY (subset_of_fig1Path (fig1Path_rlP_rlV (p :=
        k) (v := k) (by omega))))
        (not_ord_comm_suf_subset_rlV k).2.2
  | .comm, Y, hXY => by
    cases Y with
    | comm | circ | reg => trivial
    | ps => exact absurd hXY not_even_len_subset_ps.2.2.2
    | nc | ord | def_ | nil | fin | comb | mon | suf =>
      exact absurd (LanguageFamily.Subset.trans hXY (hsub (B :=
        .ps) trivial)) not_even_len_subset_ps.2.2.2
    | uf => exact absurd hXY not_comm_subset_uf
    | rlV k => exact absurd hXY (not_ord_comm_suf_subset_rlV k).2.1
    | regZ k =>
      exact absurd (LanguageFamily.Subset.trans hXY (subset_of_fig1Path (fig1Path_regZ_rlV k)))
        (not_ord_comm_suf_subset_rlV k).2.1
    | rlP k =>
      exact absurd (LanguageFamily.Subset.trans hXY (subset_of_fig1Path (fig1Path_rlP_rlV (p :=
        k) (v := k) (by omega))))
        (not_ord_comm_suf_subset_rlV k).2.1
  | .circ, Y, hXY => by
    have hC : SubregEntry.toFamily .comm ⊆ SubregEntry.toFamily .circ := hsub (A := .comm) trivial
    cases Y with
    | circ | reg => trivial
    | comm => exact absurd hXY not_circ_subset_comm
    | _ => exact False.elim (fig1Le_of_subset (LanguageFamily.Subset.trans hC hXY))
  | .uf, Y, hXY => by
    have hP1 : SubregEntry.toFamily (.rlP 0) ⊆ SubregEntry.toFamily .uf :=
      hsub (A := .rlP 0) trivial
    cases Y with
    | uf | reg => trivial
    | ps => exact absurd hXY not_even_len_subset_ps.2.2.1
    | nc | ord | def_ | nil | fin | comb | mon | suf =>
      exact absurd (LanguageFamily.Subset.trans hXY (hsub (B :=
        .ps) trivial)) not_even_len_subset_ps.2.2.1
    | circ => exact absurd (LanguageFamily.Subset.trans hP1 hXY) not_rlP1_subset_circ
    | comm =>
      exact absurd (LanguageFamily.Subset.trans hP1 (LanguageFamily.Subset.trans hXY (hsub (B :=
        .circ) trivial))) not_rlP1_subset_circ
    | rlV k => exact absurd hXY (not_uf_subset_rlV k)
    | regZ k =>
      exact absurd (LanguageFamily.Subset.trans hXY (subset_of_fig1Path (fig1Path_regZ_rlV k)))
        (not_uf_subset_rlV k)
    | rlP k =>
      exact absurd (LanguageFamily.Subset.trans hXY (subset_of_fig1Path (fig1Path_rlP_rlV (p :=
        k) (v := k) (by omega))))
        (not_uf_subset_rlV k)
  | .regZ m, Y, hXY => by
    cases m with
    | zero =>
      have hM : SubregEntry.toFamily .mon ⊆ SubregEntry.toFamily (.regZ 0) :=
        hsub (A := .mon) trivial
      cases Y with
      | mon => exact absurd hXY not_regZ1_subset_mon
      | fin => exact absurd (LanguageFamily.Subset.trans hM hXY) not_mon_subset_fin
      | comb => exact absurd (LanguageFamily.Subset.trans hM hXY) not_mon_subset_comb
      | rlP k => exact absurd (LanguageFamily.Subset.trans hM hXY) (not_mon_subset_rlP k)
      | _ => trivial
    | succ m' =>
      have hZ2 : SubregEntry.toFamily (.regZ 1) ⊆ SubregEntry.toFamily (.regZ (m' + 1)) :=
        subset_of_fig1Path (fig1Path_regZ_le (Nat.succ_le_succ (Nat.zero_le m')))
      have hC : SubregEntry.toFamily .comb ⊆ SubregEntry.toFamily (.regZ (m' + 1)) :=
        LanguageFamily.Subset.trans (hsub (A := .comb) (B := .regZ 1) (by simp [fig1Le])) hZ2
      have hM : SubregEntry.toFamily .mon ⊆ SubregEntry.toFamily (.regZ (m' + 1)) :=
        subset_of_fig1Path ((Relation.ReflTransGen.single .mon_regZ1).trans
          (fig1Path_regZ_le (Nat.zero_le _)))
      cases Y with
      | reg => trivial
      | comb => exact absurd (LanguageFamily.Subset.trans hM hXY) not_mon_subset_comb
      | ps => exact absurd (LanguageFamily.Subset.trans hZ2 hXY) not_even_len_subset_ps.2.1
      | nc | ord | def_ | nil | fin | mon | suf =>
        exact absurd (LanguageFamily.Subset.trans hZ2 (LanguageFamily.Subset.trans hXY (hsub (B :=
          .ps) trivial))) not_even_len_subset_ps.2.1
      | circ => exact absurd (LanguageFamily.Subset.trans hC hXY) not_comb_subset_circ
      | comm =>
        exact absurd (LanguageFamily.Subset.trans hC (LanguageFamily.Subset.trans hXY (hsub (B :=
          .circ) trivial))) not_comb_subset_circ
      | uf => exact absurd (LanguageFamily.Subset.trans hC hXY) not_comb_subset_uf
      | rlP k => exact absurd (LanguageFamily.Subset.trans hC hXY) (not_comb_subset_rlP k)
      | rlV k =>
        change m' + 1 ≤ k
        by_contra hnot
        have hk_le : k + 1 ≤ m' + 1 := by omega
        have hZk : SubregEntry.toFamily (.regZ (k + 1)) ⊆ SubregEntry.toFamily (.regZ (m' + 1)) :=
          subset_of_fig1Path (fig1Path_regZ_le hk_le)
        obtain ⟨L, hZ, hnV⟩ := Language.exists_regZ_succ_not_rlV (Nat.succ_pos k)
        exact hnV ((LanguageFamily.Subset.trans hZk hXY) Bool L hZ)
      | regZ k =>
        change m' + 1 ≤ k
        by_contra hnot
        have hk_le : k + 1 ≤ m' + 1 := by omega
        have hZk : SubregEntry.toFamily (.regZ (k + 1)) ⊆ SubregEntry.toFamily (.regZ (m' + 1)) :=
          subset_of_fig1Path (fig1Path_regZ_le hk_le)
        have hZV : SubregEntry.toFamily (.regZ k) ⊆ SubregEntry.toFamily (.rlV k) :=
          subset_of_fig1Path (fig1Path_regZ_rlV k)
        obtain ⟨L, hZ, hnV⟩ := Language.exists_regZ_succ_not_rlV (Nat.succ_pos k)
        exact hnV
          ((LanguageFamily.Subset.trans hZk (LanguageFamily.Subset.trans hXY hZV)) Bool L hZ)
  | .rlP m, Y, hXY => by
    cases m with
    | zero =>
      cases Y with
      | mon =>
        exact absurd (LanguageFamily.Subset.trans hXY (hsub (B :=
          .regZ 0) trivial)) (not_rlP1_subset_regZ 0)
      | regZ k => exact absurd hXY (not_rlP1_subset_regZ k)
      | comb => exact absurd hXY not_rlP1_subset_comb
      | suf => exact absurd hXY not_rlP1_subset_suf
      | comm =>
        exact absurd (LanguageFamily.Subset.trans hXY (hsub (B :=
          .circ) trivial)) not_rlP1_subset_circ
      | circ => exact absurd hXY not_rlP1_subset_circ
      | _ => trivial
    | succ m' =>
      have hP1 : SubregEntry.toFamily (.rlP 0) ⊆ SubregEntry.toFamily (.rlP (m' + 1)) :=
        subset_of_fig1Path (fig1Path_rlP_le (Nat.zero_le _))
      have hP2 : SubregEntry.toFamily (.rlP 1) ⊆ SubregEntry.toFamily (.rlP (m' + 1)) :=
        subset_of_fig1Path (fig1Path_rlP_le (Nat.succ_le_succ (Nat.zero_le m')))
      cases Y with
      | reg => trivial
      | ps => exact absurd (LanguageFamily.Subset.trans hP2 hXY) not_even_len_subset_ps.1
      | nc | ord | def_ | nil | fin | comb | mon | suf =>
        exact absurd (LanguageFamily.Subset.trans hP2 (LanguageFamily.Subset.trans hXY (hsub (B :=
          .ps) trivial))) not_even_len_subset_ps.1
      | circ => exact absurd (LanguageFamily.Subset.trans hP1 hXY) not_rlP1_subset_circ
      | comm =>
        exact absurd (LanguageFamily.Subset.trans hP1 (LanguageFamily.Subset.trans hXY (hsub (B :=
          .circ) trivial))) not_rlP1_subset_circ
      | uf => exact absurd (LanguageFamily.Subset.trans hP2 hXY) not_rlP2_subset_uf
      | regZ k => exact absurd (LanguageFamily.Subset.trans hP1 hXY) (not_rlP1_subset_regZ k)
      | rlP k =>
        change m' + 1 ≤ k
        by_contra hnot
        have hk_le : k + 1 ≤ m' + 1 := by omega
        have hPk : SubregEntry.toFamily (.rlP (k + 1)) ⊆ SubregEntry.toFamily (.rlP (m' + 1)) :=
          subset_of_fig1Path (fig1Path_rlP_le hk_le)
        obtain ⟨L, _, hP_in, hP_out⟩ := Language.exists_fin_not_rlP (k + 1)
        exact hP_out ((LanguageFamily.Subset.trans hPk hXY) (Fin (k + 2)) L hP_in)
      | rlV k =>
        change m' + 1 ≤ 2 * k + 1
        by_contra hnot
        have hk_le : 2 * k + 2 ≤ m' + 1 := by omega
        have hPk : SubregEntry.toFamily (.rlP (2 * k + 2)) ⊆
            SubregEntry.toFamily (.rlP (m' + 1)) :=
          subset_of_fig1Path (fig1Path_rlP_le hk_le)
        obtain ⟨L, hP_in, hV_out⟩ := Language.exists_rlP_odd_not_rlV (Nat.succ_pos k)
        have hP_in' : (SubregEntry.rlP (2 * k + 2)).toFamily.mem Bool L := by
          change Language.HasRightLinearRuleBound (2 * k + 2 + 1) L
          rwa [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 from by omega]
        exact hV_out ((LanguageFamily.Subset.trans hPk hXY) Bool L hP_in')
  | .rlV m, Y, hXY => by
    have hV1 : SubregEntry.toFamily (.rlV 0) ⊆ SubregEntry.toFamily (.rlV m) :=
      subset_of_fig1Path (fig1Path_rlV_le (Nat.zero_le m))
    have hP2 : SubregEntry.toFamily (.rlP 1) ⊆ SubregEntry.toFamily (.rlV m) :=
      LanguageFamily.Subset.trans (subset_of_fig1Path (.single (.rlP_even_rlV 0))) hV1
    have hC : SubregEntry.toFamily .comb ⊆ SubregEntry.toFamily (.rlV m) :=
      LanguageFamily.Subset.trans (subset_of_fig1Path (.single .comb_rlV1)) hV1
    have hP1 : SubregEntry.toFamily (.rlP 0) ⊆ SubregEntry.toFamily (.rlV m) :=
      LanguageFamily.Subset.trans (subset_of_fig1Path (fig1Path_rlP_le (Nat.zero_le 1))) hP2
    cases Y with
    | reg => trivial
    | ps => exact absurd (LanguageFamily.Subset.trans hP2 hXY) not_even_len_subset_ps.1
    | nc | ord | def_ | nil | fin | comb | mon | suf =>
      exact absurd (LanguageFamily.Subset.trans hP2 (LanguageFamily.Subset.trans hXY (hsub (B :=
        .ps) trivial))) not_even_len_subset_ps.1
    | circ => exact absurd (LanguageFamily.Subset.trans hC hXY) not_comb_subset_circ
    | comm =>
      exact absurd (LanguageFamily.Subset.trans hC (LanguageFamily.Subset.trans hXY (hsub (B :=
        .circ) trivial))) not_comb_subset_circ
    | uf => exact absurd (LanguageFamily.Subset.trans hP2 hXY) not_rlP2_subset_uf
    | regZ k => exact absurd (LanguageFamily.Subset.trans hP1 hXY) (not_rlP1_subset_regZ k)
    | rlP k => exact absurd (LanguageFamily.Subset.trans hC hXY) (not_comb_subset_rlP k)
    | rlV k =>
      change m ≤ k
      by_contra hnot
      have hk_le : k + 1 ≤ m := by omega
      have hZk : SubregEntry.toFamily (.regZ (k + 1)) ⊆ SubregEntry.toFamily (.rlV m) :=
        LanguageFamily.Subset.trans (subset_of_fig1Path (fig1Path_regZ_rlV (k + 1)))
          (subset_of_fig1Path (fig1Path_rlV_le hk_le))
      obtain ⟨L, hZ, hnV⟩ := Language.exists_regZ_succ_not_rlV (Nat.succ_pos k)
      exact hnV ((LanguageFamily.Subset.trans hZk hXY) Bool L hZ)
  | .reg, Y, hXY => by
    cases Y with
    | reg => trivial
    | ps | nc | ord | def_ | nil | fin | comb | mon | suf =>
      exact absurd (LanguageFamily.Subset.trans (hsub (A := .rlP 1) (B := .reg) trivial)
        (LanguageFamily.Subset.trans hXY (hsub (B := .ps) trivial))) not_even_len_subset_ps.1
    | circ | comm =>
      exact absurd (LanguageFamily.Subset.trans (hsub (A := .comb) (B := .reg) trivial)
        (LanguageFamily.Subset.trans hXY (hsub (B := .circ) trivial))) not_comb_subset_circ
    | uf =>
      exact absurd (LanguageFamily.Subset.trans (hsub (A := .comb) (B :=
        .reg) trivial) hXY) not_comb_subset_uf
    | rlV k =>
      exact absurd (LanguageFamily.Subset.trans (hsub (A := .ord) (B := .reg) trivial) hXY)
        (not_ord_comm_suf_subset_rlV k).1
    | regZ k =>
      exact absurd (LanguageFamily.Subset.trans (hsub (A := .rlP 0) (B := .reg) trivial) hXY)
        (not_rlP1_subset_regZ k)
    | rlP k =>
      exact absurd (LanguageFamily.Subset.trans (hsub (A := .comb) (B := .reg) trivial) hXY)
        (not_comb_subset_rlP k)
termination_by subregRank X
decreasing_by all_goals decide

private lemma not_fig1Le_symm_of_arrow {X Y : SubregEntry} (h : Fig1Arrow X Y) :
    ¬ fig1Le Y X := by
  cases h <;> simp [fig1Le]

end Fig1Proofs

/-- Exact characterization of inclusion in Figure 1: `X.toFamily ⊆ Y.toFamily` holds if and only
if there is a directed path (`Relation.ReflTransGen Fig1Arrow X Y`) in Figure 1. -/
theorem fig1_subset_iff_path (X Y : SubregEntry) :
    X.toFamily ⊆ Y.toFamily ↔ Relation.ReflTransGen Fig1Arrow X Y :=
  ⟨fun h ↦ fig1Path_of_fig1Le (fig1Le_of_subset h), subset_of_fig1Path⟩

/-- Every directed arrow in Figure 1 represents a strict inclusion `X.toFamily ⊂ Y.toFamily`. -/
theorem Fig1Arrow.ssubset {X Y : SubregEntry} (h : Fig1Arrow X Y) :
    X.toFamily ⊂ Y.toFamily :=
  ⟨h.subset, fun hYX ↦ not_fig1Le_symm_of_arrow h (fig1Le_of_subset hYX)⟩

/-- **Theorem 2.1 (`\label{th-subreg-hier}`, `ic-hier-comp-rev.tex` lines 464–468)**:
1. Every arrow `Fig1Arrow X Y` in Figure 1 holds as a proper inclusion
   `X.toFamily ⊂ Y.toFamily`.
2. `X.toFamily ⊆ Y.toFamily ↔ Relation.ReflTransGen Fig1Arrow X Y`.
3. Any two entries `X, Y` not connected by a directed path in either direction are incomparable
   (`LanguageFamily.Incomparable X.toFamily Y.toFamily`). -/
theorem th_subreg_hier :
    (∀ {X Y : SubregEntry}, Fig1Arrow X Y → X.toFamily ⊂ Y.toFamily) ∧
    (∀ X Y : SubregEntry, X.toFamily ⊆ Y.toFamily ↔ Relation.ReflTransGen Fig1Arrow X Y) ∧
    (∀ {X Y : SubregEntry},
      ¬ Relation.ReflTransGen Fig1Arrow X Y →
      ¬ Relation.ReflTransGen Fig1Arrow Y X →
      LanguageFamily.Incomparable X.toFamily Y.toFamily) :=
  ⟨fun h ↦ h.ssubset,
   fig1_subset_iff_path,
   fun hXY hYX ↦ ⟨fun h ↦ hXY ((fig1_subset_iff_path _ _).mp h),
                  fun h ↦ hYX ((fig1_subset_iff_path _ _).mp h)⟩⟩

end Papers.arxiv_2309_08724
