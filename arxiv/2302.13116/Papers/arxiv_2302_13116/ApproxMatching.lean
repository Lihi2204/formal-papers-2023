module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.ApproxMatchingRel
public import Papers.arxiv_2302_13116.SyncElemMatching
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mathrm{FO}[+]$-Definable Approximate Matching for Length-Synchronous VPLs (Section 5.3)

This module formalizes Proposition `ptn:Approximate_matching_length-sync` (`longversion.tex:4376`)
of *"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`), realizing the semantic relations `approxRel` and `approxRelUp` of
`ApproxMatchingRel` as $\mathrm{FO}_\Sigma[+]$ formulas via `synchronous_element_matching`.

## Main definitions

* `openWMFormula`, `kappaFormula`, `chainFormula`, `muFormula`, `muUpFormula`

## Main results

* `approxMatching_of_lengthSynchronous`: Proposition `ptn:Approximate_matching_length-sync`
-/

public section

namespace Papers.arxiv_2302_13116

open WordFOFormula

/-! ### $\mathrm{FO}_\Sigma[+]$ realization of `approxRel` and `approxRelUp`
(`ptn:Approximate_matching_length-sync`) -/

section FOApprox

variable {α : Type} [Fintype α] (V : VPAlphabet α) (L : Language α)

/-- `FO[+]` formula for `openWMRel R a b` given a 2-variable formula `ρ` for `R`. -/
def openWMFormula (ρ : WordFOFormula α 2) {m : ℕ} (a b : Fin m) : WordFOFormula α m :=
  or (succOfAdd a b)
    (.ex (.ex (and (succOfAdd a.castSucc.castSucc (Fin.last m).castSucc)
      (and (succOfAdd (Fin.last (m + 1)) b.castSucc.castSucc)
        (ρ.rename ![(Fin.last m).castSucc, Fin.last (m + 1)])))))

omit [Fintype α] in
theorem isFOPlus_openWMFormula {ρ : WordFOFormula α 2} (hρ : ρ.IsFOPlus)
    {m : ℕ} (a b : Fin m) : (openWMFormula ρ a b).IsFOPlus :=
  isFOPlus_or (isFOPlus_succOfAdd a b)
    (isFOPlus_and (isFOPlus_succOfAdd _ _)
      (isFOPlus_and (isFOPlus_succOfAdd _ _) (hρ.rename _)))

omit [Fintype α] in
theorem realize_openWMFormula {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {ρ : WordFOFormula α 2} (hρ : ρ.IsFOArb) {R : Fin ℓ → Fin ℓ → Prop}
    (hR : ∀ a b : Fin ℓ, ρ.Realize w (fun _ _ => False) ![a, b] ↔ R a b)
    {a b : Fin m} {v : Fin m → Fin ℓ} :
    (openWMFormula ρ a b).Realize w M v ↔ openWMRel R (v a) (v b) := by
  simp only [openWMFormula, realize_or, realize_succOfAdd, Realize, realize_and,
    realize_rename, Fin.snoc_last, Fin.snoc_castSucc, openWMRel_iff]
  constructor
  · rintro (h | ⟨a', b', ha', hb', hρ'⟩)
    · exact .inl h.symm
    · rw [realize_indep_match hρ (M₂ := fun _ _ => False)] at hρ'
      have hcomp : Fin.snoc (Fin.snoc v a') b' ∘ ![(Fin.last m).castSucc, Fin.last (m + 1)] =
          ![a', b'] := by
        funext k; fin_cases k <;> simp
      rw [hcomp, hR] at hρ'
      exact .inr ⟨a', b', ha', hb'.symm, hρ'⟩
  · rintro (h | ⟨a', b', ha', hb', hRab⟩)
    · exact .inl h.symm
    · refine .inr ⟨a', b', ha', hb'.symm, ?_⟩
      rw [realize_indep_match hρ (M₂ := fun _ _ => False)]
      have hcomp : Fin.snoc (Fin.snoc v a') b' ∘ ![(Fin.last m).castSucc, Fin.last (m + 1)] =
          ![a', b'] := by
        funext k; fin_cases k <;> simp
      rw [hcomp, hR]
      exact hRab

/-- `FO[+]` formula for `kappaRel V w R m x x' y' y`. -/
noncomputable def kappaFormula (ρ : WordFOFormula α 2) : ℕ → WordFOFormula α 4
  | 0 =>
      and (eqOfAdd 0 1) (and (eqOfAdd 2 3)
        (and (ltOfAdd 0 3) (and (kindPred V .call 0) (kindPred V .ret 3))))
  | m + 1 =>
      and (kindPred V .call 0) (and (kindPred V .ret 3)
        (.ex (.ex (and (ltOfAdd 0 4) (and (ltOfAdd 5 3)
          (and (openWMFormula ρ 0 4) (and (openWMFormula ρ 5 3)
            ((kappaFormula ρ m).rename ![4, 1, 2, 5]))))))))

theorem isFOPlus_kappaFormula {ρ : WordFOFormula α 2} (hρ : ρ.IsFOPlus) (m : ℕ) :
    (kappaFormula V ρ m).IsFOPlus := by
  induction m with
  | zero =>
    exact isFOPlus_and (isFOPlus_eqOfAdd _ _)
      (isFOPlus_and (isFOPlus_eqOfAdd _ _)
        (isFOPlus_and (isFOPlus_ltOfAdd _ _)
          (isFOPlus_and (isFOPlus_kindPred V _ _) (isFOPlus_kindPred V _ _))))
  | succ m ih =>
    exact isFOPlus_and (isFOPlus_kindPred V _ _)
      (isFOPlus_and (isFOPlus_kindPred V _ _)
        (isFOPlus_and (isFOPlus_ltOfAdd _ _)
          (isFOPlus_and (isFOPlus_ltOfAdd _ _)
            (isFOPlus_and (isFOPlus_openWMFormula hρ _ _)
              (isFOPlus_and (isFOPlus_openWMFormula hρ _ _) (ih.rename _))))))

theorem realize_kappaFormula {w : List α} {M : Fin w.length → Fin w.length → Prop}
    {ρ : WordFOFormula α 2} (hρ : ρ.IsFOArb) {R : Fin w.length → Fin w.length → Prop}
    (hR : ∀ a b : Fin w.length,
      ρ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![a, b] ↔ R a b)
    (m : ℕ) (x x' y' y : Fin w.length) :
    (kappaFormula V ρ m).Realize (fun k : Fin w.length => w[k]) M ![x, x', y', y] ↔
      kappaRel V w R m x x' y' y := by
  induction m generalizing x y with
  | zero =>
    simp only [kappaFormula, realize_and, realize_eqOfAdd, realize_ltOfAdd, realize_kindPred,
      kappaRel_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rfl
  | succ m ih =>
    simp only [kappaFormula, realize_and, realize_kindPred, Realize, realize_ltOfAdd,
      realize_openWMFormula hρ hR, realize_rename, kappaRel_succ,
      Matrix.cons_val_zero, Matrix.cons_val]
    constructor
    · rintro ⟨hx, hy, x₁, y₁, hlt1, hlt2, hop1, hop2, hrec⟩
      have hcomp : Fin.snoc (Fin.snoc ![x, x', y', y] x₁) y₁ ∘ ![4, 1, 2, 5] =
          ![x₁, x', y', y₁] := by
        funext k; fin_cases k <;> rfl
      rw [hcomp, ih x₁ y₁] at hrec
      exact ⟨hx, hy, x₁, y₁, hlt1, hlt2, hop1, hop2, hrec⟩
    · rintro ⟨hx, hy, x₁, y₁, hlt1, hlt2, hop1, hop2, hrec⟩
      refine ⟨hx, hy, x₁, y₁, hlt1, hlt2, hop1, hop2, ?_⟩
      have hcomp : Fin.snoc (Fin.snoc ![x, x', y', y] x₁) y₁ ∘ ![4, 1, 2, 5] =
          ![x₁, x', y', y₁] := by
        funext k; fin_cases k <;> rfl
      rw [hcomp, ih x₁ y₁]
      exact hrec

/-- `FO[+]` formula for `chainRel` given a list of reachable element formulas `πs`. -/
noncomputable def chainFormula (πs : List (WordFOFormula α 4)) (ρ : WordFOFormula α 2) :
    List ℕ → WordFOFormula α 2
  | [] => .falsum
  | [m] =>
      .ex (.ex (and ((kappaFormula V ρ m).rename ![0, 2, 3, 1]) (openWMFormula ρ 2 3)))
  | m :: m' :: rest =>
      .ex (.ex (.ex (.ex
        (and ((kappaFormula V ρ m).rename ![0, 2, 5, 1])
          (and (ltOfAdd 2 3) (and (ltOfAdd 4 5)
            (and (.ex (.ex (and (succOfAdd 2 6) (and (succOfAdd 7 5)
                (listOr (πs.map fun πf => πf.rename ![6, 3, 4, 7]))))))
              ((chainFormula πs ρ (m' :: rest)).rename ![3, 4]))))))))

theorem isFOPlus_chainFormula {πs : List (WordFOFormula α 4)}
    (hπs : ∀ φ ∈ πs, φ.IsFOPlus) {ρ : WordFOFormula α 2} (hρ : ρ.IsFOPlus) (ds : List ℕ) :
    (chainFormula V πs ρ ds).IsFOPlus := by
  induction ds with
  | nil => trivial
  | cons m rest ih =>
    cases rest with
    | nil =>
      exact isFOPlus_and ((isFOPlus_kappaFormula V hρ m).rename _) (isFOPlus_openWMFormula hρ _ _)
    | cons m' rest' =>
      refine isFOPlus_and ((isFOPlus_kappaFormula V hρ m).rename _)
        (isFOPlus_and (isFOPlus_ltOfAdd _ _)
          (isFOPlus_and (isFOPlus_ltOfAdd _ _)
            (isFOPlus_and (isFOPlus_and (isFOPlus_succOfAdd _ _)
              (isFOPlus_and (isFOPlus_succOfAdd _ _) (isFOPlus_listOr ?_)))
              (ih.rename _))))
      intro ψ hψ
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
      exact (hπs φ hφ).rename _

theorem realize_chainFormula {w : List α} {M : Fin w.length → Fin w.length → Prop}
    {π : (syntacticExtAlgebra V L).O → (w : List α) →
      Fin w.length → Fin w.length → Fin w.length → Fin w.length → Prop}
    {πs : List (WordFOFormula α 4)} (hπs_arb : ∀ φ ∈ πs, φ.IsFOArb)
    (hπs_iff : ∀ (a x₁ y₁ b : Fin w.length),
      (∃ φ ∈ πs, φ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![a, x₁, y₁, b]) ↔
      (∃ e : (syntacticExtAlgebra V L).O,
        IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e ∧ π e w a x₁ y₁ b))
    {ρ : WordFOFormula α 2} (hρ : ρ.IsFOArb) {R : Fin w.length → Fin w.length → Prop}
    (hR : ∀ a b : Fin w.length,
      ρ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![a, b] ↔ R a b)
    (ds : List ℕ) (x y : Fin w.length) :
    (chainFormula V πs ρ ds).Realize (fun k : Fin w.length => w[k]) M ![x, y] ↔
      chainRel V L π w R ds x y := by
  induction ds generalizing x y with
  | nil => rfl
  | cons m rest ih =>
    cases rest with
    | nil =>
      simp only [chainFormula, Realize, realize_and, realize_rename, realize_openWMFormula hρ hR,
        chainRel_singleton]
      refine exists_congr fun x' => exists_congr fun y' => and_congr ?_ Iff.rfl
      have hcomp : Fin.snoc (Fin.snoc ![x, y] x') y' ∘ ![0, 2, 3, 1] = ![x, x', y', y] := by
        funext k; fin_cases k <;> rfl
      rw [hcomp]
      exact realize_kappaFormula V hρ hR m x x' y' y
    | cons m' rest' =>
      simp only [chainFormula, Realize, realize_and, realize_rename, realize_ltOfAdd,
        realize_succOfAdd, realize_listOr, List.mem_map,
          chainRel_cons_cons]
      refine exists_congr fun x' => exists_congr fun x₁ => exists_congr fun y₁ =>
        exists_congr fun y' => ?_
      have hcK : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![x, y] x') x₁) y₁) y' ∘ ![0, 2, 5, 1] =
          ![x, x', y', y] := by funext k; fin_cases k <;> rfl
      have hcC : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![x, y] x') x₁) y₁) y' ∘ ![3, 4] =
          ![x₁, y₁] := by funext k; fin_cases k <;> rfl
      rw [hcK, hcC, realize_kappaFormula V hρ hR m x x' y' y, ih x₁ y₁]
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl)))
      constructor
      · rintro ⟨a, b, ha, hb, _, ⟨φ, hφ, rfl⟩, hφr⟩
        rw [realize_rename, realize_indep_match (hπs_arb φ hφ) (M₂ := fun _ _ => False)] at hφr
        have hcP : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![x, y] x') x₁) y₁)
            y') a) b ∘ ![6, 3, 4, 7] = ![a, x₁, y₁, b] := by funext k; fin_cases k <;> rfl
        rw [hcP] at hφr
        obtain ⟨e, hreach, hπe⟩ := (hπs_iff a x₁ y₁ b).mp ⟨φ, hφ, hφr⟩
        exact ⟨e, hreach, a, b, ha, hb.symm, hπe⟩
      · rintro ⟨e, hreach, a, b, ha, hb, hπe⟩
        obtain ⟨φ, hφ, hφr⟩ := (hπs_iff a x₁ y₁ b).mpr ⟨e, hreach, hπe⟩
        refine ⟨a, b, ha, hb.symm, _, ⟨φ, hφ, rfl⟩, ?_⟩
        rw [realize_rename, realize_indep_match (hπs_arb φ hφ) (M₂ := fun _ _ => False)]
        have hcP : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![x, y] x') x₁) y₁)
            y') a) b ∘ ![6, 3, 4, 7] = ![a, x₁, y₁, b] := by funext k; fin_cases k <;> rfl
        rw [hcP]; exact hφr

mutual
  /-- `FO[+]` formula $\mu_d(x, y)$ (`longversion.tex:4460, 4467`). -/
  noncomputable def muFormula (budget : ℕ) (πs : List (WordFOFormula α 4)) : ℕ → WordFOFormula α 2
    | 0 =>
        and (leOfAdd 0 1) (all (.imp (and (leOfAdd 0 2) (leOfAdd 2 1)) (kindPred V .int 2)))
    | d + 1 =>
        let up := muUpFormula budget πs (d + 1)
        and (leOfAdd 0 1)
          (all (.imp (and (leOfAdd 0 2) (leOfAdd 2 1))
            (or (kindPred V .int 2)
              (.ex (and (leOfAdd 0 3) (and (leOfAdd 3 1)
                (or (and (kindPred V .call 2) (and (kindPred V .ret 3) (up.rename ![2, 3])))
                  (and (kindPred V .call 3) (and (kindPred V .ret 2) (up.rename ![3, 2]))))))))))

  /-- `FO[+]` formula $\mu_d^\uparrow(x, y)$ (`longversion.tex:4460, 4630`). -/
  noncomputable def muUpFormula (budget : ℕ) (πs : List (WordFOFormula α 4)) : ℕ → WordFOFormula α 2
    | 0 => .falsum
    | d + 1 =>
        listOr ((validChainShapes budget).map fun ds =>
          chainFormula V πs (muFormula budget πs d) ds)
end

theorem isFOPlus_mu_aux (budget : ℕ) {πs : List (WordFOFormula α 4)}
    (hπs : ∀ φ ∈ πs, φ.IsFOPlus) (d : ℕ) :
    (muUpFormula V budget πs d).IsFOPlus ∧ (muFormula V budget πs d).IsFOPlus := by
  induction d with
  | zero =>
    rw [muUpFormula, muFormula]
    refine ⟨trivial, isFOPlus_and (isFOPlus_leOfAdd _ _) (isFOPlus_all ⟨?_, ?_⟩)⟩
    · exact isFOPlus_and (isFOPlus_leOfAdd _ _) (isFOPlus_leOfAdd _ _)
    · exact isFOPlus_kindPred V _ _
  | succ d ih =>
    have hup : (muUpFormula V budget πs (d + 1)).IsFOPlus := by
      rw [muUpFormula]
      apply isFOPlus_listOr
      intro φ hφ
      obtain ⟨ds, _, rfl⟩ := List.mem_map.mp hφ
      exact isFOPlus_chainFormula V hπs ih.2 ds
    refine ⟨hup, ?_⟩
    rw [muFormula]
    refine isFOPlus_and (isFOPlus_leOfAdd _ _) (isFOPlus_all ⟨?_, ?_⟩)
    · exact isFOPlus_and (isFOPlus_leOfAdd _ _) (isFOPlus_leOfAdd _ _)
    · exact isFOPlus_or (isFOPlus_kindPred V _ _)
        (isFOPlus_and (isFOPlus_leOfAdd _ _) (isFOPlus_and (isFOPlus_leOfAdd _ _)
          (isFOPlus_or
            (isFOPlus_and (isFOPlus_kindPred V _ _)
              (isFOPlus_and (isFOPlus_kindPred V _ _) (hup.rename _)))
            (isFOPlus_and (isFOPlus_kindPred V _ _)
              (isFOPlus_and (isFOPlus_kindPred V _ _) (hup.rename _))))))

theorem realize_mu_aux (budget : ℕ)
    {π : (syntacticExtAlgebra V L).O → (w : List α) →
      Fin w.length → Fin w.length → Fin w.length → Fin w.length → Prop}
    {πs : List (WordFOFormula α 4)} (hπs : ∀ φ ∈ πs, φ.IsFOPlus)
    (hπs_iff : ∀ (w : List α) (a x₁ y₁ b : Fin w.length),
      (∃ φ ∈ πs, φ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![a, x₁, y₁, b]) ↔
      (∃ e : (syntacticExtAlgebra V L).O,
        IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e ∧ π e w a x₁ y₁ b))
    (d : ℕ) (w : List α) :
    (∀ x y : Fin w.length,
      (muUpFormula V budget πs d).Realize (fun k : Fin w.length => w[k]) (fun _ _ => False)
        ![x, y] ↔ approxRelUp V L budget π w d x y) ∧
    (∀ x y : Fin w.length,
      (muFormula V budget πs d).Realize (fun k : Fin w.length => w[k]) (fun _ _ => False)
        ![x, y] ↔ approxRel V L budget π w d x y) := by
  induction d with
  | zero =>
    refine ⟨fun _ _ => by rw [muUpFormula, approxRelUp]; rfl, fun x y => ?_⟩
    rw [muFormula, approxRel]
    simp only [realize_and, realize_leOfAdd, realize_all, Realize, realize_kindPred,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine and_congr Iff.rfl (forall_congr' fun z => ?_)
    have h1 : Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 0 = x := rfl
    have h2 : Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 1 = y := rfl
    have h3 : Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 2 = z := rfl
    rw [h1, h2, h3, and_imp]; rfl
  | succ d ih =>
    have hfo_d := (isFOPlus_mu_aux V budget hπs d).2.isFOArb
    have hup : ∀ x y : Fin w.length,
        (muUpFormula V budget πs (d + 1)).Realize (fun k : Fin w.length => w[k]) (fun _ _ => False)
          ![x, y] ↔ approxRelUp V L budget π w (d + 1) x y := by
      intro x y
      rw [muUpFormula, approxRelUp]
      simp only [realize_listOr, List.mem_map]
      constructor
      · rintro ⟨_, ⟨ds, hds, rfl⟩, hch⟩
        exact ⟨ds, hds, (realize_chainFormula V L (fun φ hφ => (hπs φ hφ).isFOArb)
          (hπs_iff w) hfo_d ih.2 ds x y).mp hch⟩
      · rintro ⟨ds, hds, hch⟩
        exact ⟨_, ⟨ds, hds, rfl⟩, (realize_chainFormula V L (fun φ hφ => (hπs φ hφ).isFOArb)
          (hπs_iff w) hfo_d ih.2 ds x y).mpr hch⟩
    refine ⟨hup, fun x y => ?_⟩
    rw [muFormula, approxRel]
    simp only [realize_and, realize_leOfAdd, realize_all, Realize, realize_or,
      realize_kindPred, realize_rename, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine and_congr Iff.rfl (forall_congr' fun z => ?_)
    have h1 : Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 0 = x := rfl
    have h2 : Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 1 = y := rfl
    have h3 : Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 2 = z := rfl
    rw [h1, h2, h3, and_imp]
    refine imp_congr Iff.rfl (imp_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun z' => ?_)))
    have h4 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![x, y] z) z' 0 = x := rfl
    have h5 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![x, y] z) z' 1 = y := rfl
    have h6 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![x, y] z) z' 2 = z := rfl
    have h7 : Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc ![x, y] z) z' 3 = z' := rfl
    have hc1 : Fin.snoc (Fin.snoc ![x, y] z) z' ∘ ![2, 3] = ![z, z'] := by
      funext k; fin_cases k <;> rfl
    have hc2 : Fin.snoc (Fin.snoc ![x, y] z) z' ∘ ![3, 2] = ![z', z] := by
      funext k; fin_cases k <;> rfl
    rw [h4, h5, h6, h7, hc1, hc2, hup z z', hup z' z]
    rfl

end FOApprox

/-! ### Proposition `ptn:Approximate_matching_length-sync` (`longversion.tex:4376`) -/

/-- **Proposition `ptn:Approximate_matching_length-sync`** (`longversion.tex:4376`):
if `L` is a length-synchronous VPL, then there exists an $\mathrm{FO}_\Sigma[+]$ formula
$\mu(x, y)$ defining an approximate matching relative to `L`. -/
theorem approxMatching_of_lengthSynchronous {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α}
    (hvpl : IsVPL V L) (hls : IsLengthSynchronousVPL V L) :
    ∃ μ : WordFOFormula α 2, μ.IsFOPlus ∧
      IsApproxMatching V L
        (fun w i j => μ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![i, j]) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨_, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
  have : Fintype (syntacticExtAlgebra V L).O := Fintype.ofFinite _
  have hwls : IsWeaklyLengthSynchronousVPL V L := hls.weakly
  obtain ⟨dL, hdL⟩ := bounded_nestingDepth_of_weaklyLengthSynchronous hvpl hwls
  have hstab_ls : ∀ e : (syntacticExtAlgebra V L).O,
      IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e →
      IsLengthSynchronousSet (stabCtx (syntacticHom V L) e) :=
    (isLengthSynchronousHom_iff_stabCtx (syntacticHom V L) (syntacticAccept V L)).mp hls
  have hpi_ex : ∀ e : (syntacticExtAlgebra V L).O,
      ∃ φ : WordFOFormula α 4, φ.IsFOPlus ∧
        (IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e →
          ∀ (w : List α) (i i' j' j : Fin w.length),
            i.val ≤ i'.val → i'.val < j'.val → j'.val ≤ j.val →
            let u := (w.drop i.val).take (i'.val - i.val + 1)
            let v := (w.drop j'.val).take (j.val - j'.val + 1)
            (φ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![i, i', j', j] →
              WellMatched V (u ++ v)) ∧
            (∀ hwm : WellMatched V (u ++ v),
              0 < heightDelta V u →
              (⟨u, v, hwm⟩ : Context V) ∈ stabCtx (syntacticHom V L) e →
              φ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![i, i', j', j])) := by
    intro e
    by_cases hr : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e
    · obtain ⟨φ, hφ, hspec⟩ := synchronous_element_matching hvpl hwls hr (hstab_ls e hr)
      exact ⟨φ, hφ, fun _ => hspec⟩
    · exact ⟨.falsum, trivial, fun h => absurd h hr⟩
  choose πForm hπForm_fo hπForm_spec using hpi_ex
  let π : (syntacticExtAlgebra V L).O → (w : List α) →
      Fin w.length → Fin w.length → Fin w.length → Fin w.length → Prop :=
    fun e w a x₁ y₁ b =>
      (πForm e).Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![a, x₁, y₁, b]
  have hπ_spec : ApproxPredSpec π := fun e hreach => hπForm_spec e hreach
  let reachList : List (syntacticExtAlgebra V L).O :=
    (Finset.univ.filter fun e =>
      IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e).toList
  let πs : List (WordFOFormula α 4) := reachList.map πForm
  have hπs_fo : ∀ φ ∈ πs, φ.IsFOPlus := by
    intro φ hφ
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hφ
    exact hπForm_fo e
  have hπs_iff : ∀ (w : List α) (a x₁ y₁ b : Fin w.length),
      (∃ φ ∈ πs, φ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![a, x₁, y₁, b]) ↔
      (∃ e : (syntacticExtAlgebra V L).O,
        IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e ∧ π e w a x₁ y₁ b) := by
    intro w a x₁ y₁ b
    simp only [πs, reachList, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨e, hreach, rfl⟩, hreal⟩; exact ⟨e, hreach, hreal⟩
    · rintro ⟨e, hreach, hreal⟩; exact ⟨πForm e, ⟨e, hreach, rfl⟩, hreal⟩
  let budget := 3 * Nat.card (syntacticExtAlgebra V L).O
  let μ := muUpFormula V budget πs dL
  have hμ_fo : μ.IsFOPlus := (isFOPlus_mu_aux V budget hπs_fo dL).1
  have happrox := approxRelUp_isApproxMatching hvpl hdL hπ_spec budget le_rfl
  refine ⟨μ, hμ_fo, ?_⟩
  have hrel_eq : (fun (w : List α) (i j : Fin w.length) =>
      μ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) ![i, j]) =
      (fun w => approxRelUp V L budget π w dL) := by
    funext w i j
    exact propext ((realize_mu_aux V L budget hπs_fo hπs_iff dL w).1 i j)
  rwa [hrel_eq]

end Papers.arxiv_2302_13116
