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

public import Papers.arxiv_2302_13116.IntermediateRedBase
public import Papers.arxiv_2302_13116.ApproxMatching
import Papers.arxiv_2302_13116.UpperBoundChi
import Papers.arxiv_2302_13116.LowerBoundsElem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Oracle Approximate Matching and Unconditional Lemma `lemma reduction element`

This module combines the Section 5.3 approximate-matching construction (`ApproxMatching`) with
Section 5.4 marked-context oracles (`IntermediateOracle`, `IntermediateRedBase`) to prove:

1. **Oracle-aided approximate matching (`approxMatching_oracle_of_wls`)**: for every weakly
   length-synchronous VPL $L$, there is a match-free `OracleFOFormula` $\mu(x, y)$ over the oracle
   family $\{M_e\}_{e \in \mathcal{Z}}$ defining an approximate matching relative to $L$
   (`longversion.tex:6235–6240`).
2. **Unconditional Lemma `lemma reduction element` (`longversion.tex:3366`)**: for every VPL $L$,
   * $\varphi_L^{-1}(r) \le_{\mathrm{cd}} L$ for every $\varphi_L(L)$-reachable $r \in R_L$
     (`preimageR_cdReduces`), and
   * $L_e \le_{\mathrm{cd}} L$ for every $\varphi_L(L)$-reachable $e \in O_L$
     (`langOfElem_cdReduces`).

## Main definitions

* `NonSyncReachableO`
* `oracleOpenWMFormula`, `oracleKappaFormula`, `oracleChainFormula`, `oracleMuFormula`,
  `oracleMuUpFormula`

## Main results

* `approxMatching_oracle_of_wls`: oracle-aided approximate matching for every WLS VPL
* `preimageR_cdReduces`: Lemma `lemma reduction element` (first point)
* `langOfElem_cdReduces`: Lemma `lemma reduction element` (second point)
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Oracle-aided approximate matching formulas -/

/-- The finite index type $\mathcal{Z} \subseteq O_L$ of $\varphi_L(L)$-reachable elements whose
stabilizer context set is not length-synchronous. -/
abbrev NonSyncReachableO {α : Type*} (V : VPAlphabet α) (L : Language α) : Type _ :=
  { e : (syntacticExtAlgebra V L).O //
      IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e ∧
      ¬ IsLengthSynchronousSet (stabCtx (syntacticHom V L) e) }

section OracleApprox

variable {α ι : Type} [Fintype α] (V : VPAlphabet α) (L : Language α)

/-- `OracleFOFormula` version of `openWMFormula` (`openWMRel R a b`). -/
def oracleOpenWMFormula (ρ : OracleFOFormula α ι 2) {m : ℕ} (a b : Fin m) :
    OracleFOFormula α ι m :=
  OracleFOFormula.or (OracleFOFormula.ofWordFO (WordFOFormula.succOfAdd a b))
    (.ex (.ex (OracleFOFormula.and
      (OracleFOFormula.ofWordFO (WordFOFormula.succOfAdd a.castSucc.castSucc (Fin.last m).castSucc))
      (OracleFOFormula.and
        (OracleFOFormula.ofWordFO (WordFOFormula.succOfAdd (Fin.last (m + 1)) b.castSucc.castSucc))
        (ρ.rename ![(Fin.last m).castSucc, Fin.last (m + 1)])))))

omit [Fintype α] in
theorem isOracleFOArb_oracleOpenWMFormula {ρ : OracleFOFormula α ι 2} (hρ : ρ.IsOracleFOArb)
    {m : ℕ} (a b : Fin m) : (oracleOpenWMFormula ρ a b).IsOracleFOArb :=
  OracleFOFormula.isOracleFOArb_or
    (OracleFOFormula.isOracleFOArb_ofWordFO (WordFOFormula.isFOPlus_succOfAdd a b).isFOArb)
    (OracleFOFormula.isOracleFOArb_and
      (OracleFOFormula.isOracleFOArb_ofWordFO (WordFOFormula.isFOPlus_succOfAdd _ _).isFOArb)
      (OracleFOFormula.isOracleFOArb_and
        (OracleFOFormula.isOracleFOArb_ofWordFO (WordFOFormula.isFOPlus_succOfAdd _ _).isFOArb)
        (hρ.rename _)))

omit [Fintype α] in
theorem realize_oracleOpenWMFormula {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop}
    {O : ι → Language (Option α)} {ρ : OracleFOFormula α ι 2} (hρ : ρ.IsOracleFOArb)
    {R : Fin ℓ → Fin ℓ → Prop}
    (hR : ∀ a b : Fin ℓ, ρ.Realize w (fun _ _ => False) O ![a, b] ↔ R a b)
    {a b : Fin m} {v : Fin m → Fin ℓ} :
    (oracleOpenWMFormula ρ a b).Realize w M O v ↔ openWMRel R (v a) (v b) := by
  simp only [oracleOpenWMFormula, OracleFOFormula.realize_or, OracleFOFormula.realize_ofWordFO,
    WordFOFormula.realize_succOfAdd,
          OracleFOFormula.realize_ex, OracleFOFormula.realize_and,
    OracleFOFormula.realize_rename, Fin.snoc_last, Fin.snoc_castSucc, openWMRel_iff]
  constructor
  · rintro (h | ⟨a', b', ha', hb', hρ'⟩)
    · exact .inl h.symm
    · rw [OracleFOFormula.realize_indep_match hρ (M₂ := fun _ _ => False)] at hρ'
      have hcomp : Fin.snoc (Fin.snoc v a') b' ∘ ![(Fin.last m).castSucc, Fin.last (m + 1)] =
          ![a', b'] := by funext k; fin_cases k <;> simp
      rw [hcomp, hR] at hρ'
      exact .inr ⟨a', b', ha', hb'.symm, hρ'⟩
  · rintro (h | ⟨a', b', ha', hb', hRab⟩)
    · exact .inl h.symm
    · refine .inr ⟨a', b', ha', hb'.symm, ?_⟩
      rw [OracleFOFormula.realize_indep_match hρ (M₂ := fun _ _ => False)]
      have hcomp : Fin.snoc (Fin.snoc v a') b' ∘ ![(Fin.last m).castSucc, Fin.last (m + 1)] =
          ![a', b'] := by funext k; fin_cases k <;> simp
      rw [hcomp, hR]
      exact hRab

/-- `OracleFOFormula` version of `kappaFormula` (`kappaRel V w R m x x' y' y`). -/
noncomputable def oracleKappaFormula (ρ : OracleFOFormula α ι 2) : ℕ → OracleFOFormula α ι 4
  | 0 =>
      OracleFOFormula.ofWordFO
        (WordFOFormula.and (WordFOFormula.eqOfAdd 0 1)
          (WordFOFormula.and (WordFOFormula.eqOfAdd 2 3)
            (WordFOFormula.and (WordFOFormula.ltOfAdd 0 3)
              (WordFOFormula.and (kindPred V .call 0)
                (kindPred V .ret 3)))))
  | m + 1 =>
      OracleFOFormula.and (OracleFOFormula.ofWordFO (kindPred V .call 0))
        (OracleFOFormula.and (OracleFOFormula.ofWordFO (kindPred V .ret 3))
          (.ex (.ex (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 0 4))
            (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 5 3))
              (OracleFOFormula.and (oracleOpenWMFormula ρ 0 4)
                (OracleFOFormula.and (oracleOpenWMFormula ρ 5 3)
                  ((oracleKappaFormula ρ m).rename ![4, 1, 2, 5]))))))))

theorem isOracleFOArb_oracleKappaFormula {ρ : OracleFOFormula α ι 2} (hρ : ρ.IsOracleFOArb)
    (m : ℕ) : (oracleKappaFormula V ρ m).IsOracleFOArb := by
  induction m with
  | zero =>
    refine OracleFOFormula.isOracleFOArb_ofWordFO ?_
    exact (WordFOFormula.isFOPlus_and (WordFOFormula.isFOPlus_eqOfAdd _ _)
      (WordFOFormula.isFOPlus_and (WordFOFormula.isFOPlus_eqOfAdd _ _)
        (WordFOFormula.isFOPlus_and (WordFOFormula.isFOPlus_ltOfAdd _ _)
          (WordFOFormula.isFOPlus_and (isFOPlus_kindPred V _ _)
            (isFOPlus_kindPred V _ _))))).isFOArb
  | succ m ih =>
    exact OracleFOFormula.isOracleFOArb_and
      (OracleFOFormula.isOracleFOArb_ofWordFO (isFOPlus_kindPred V _ _).isFOArb)
      (OracleFOFormula.isOracleFOArb_and
        (OracleFOFormula.isOracleFOArb_ofWordFO (isFOPlus_kindPred V _ _).isFOArb)
        (OracleFOFormula.isOracleFOArb_and
          (OracleFOFormula.isOracleFOArb_ofWordFO (WordFOFormula.isFOPlus_ltOfAdd _ _).isFOArb)
          (OracleFOFormula.isOracleFOArb_and
            (OracleFOFormula.isOracleFOArb_ofWordFO (WordFOFormula.isFOPlus_ltOfAdd _ _).isFOArb)
            (OracleFOFormula.isOracleFOArb_and (isOracleFOArb_oracleOpenWMFormula hρ _ _)
              (OracleFOFormula.isOracleFOArb_and (isOracleFOArb_oracleOpenWMFormula hρ _ _)
                (ih.rename _))))))

theorem realize_oracleKappaFormula {w : List α} {M : Fin w.length → Fin w.length → Prop}
    {O : ι → Language (Option α)} {ρ : OracleFOFormula α ι 2} (hρ : ρ.IsOracleFOArb)
    {R : Fin w.length → Fin w.length → Prop}
    (hR : ∀ a b : Fin w.length,
      ρ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) O ![a, b] ↔ R a b)
    (m : ℕ) (x x' y' y : Fin w.length) :
    (oracleKappaFormula V ρ m).Realize (fun k : Fin w.length => w[k]) M O ![x, x', y', y] ↔
      kappaRel V w R m x x' y' y := by
  induction m generalizing x y with
  | zero =>
    simp only [oracleKappaFormula, OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_and,
      WordFOFormula.realize_eqOfAdd, WordFOFormula.realize_ltOfAdd, realize_kindPred,
      kappaRel_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rfl
  | succ m ih =>
    simp only [oracleKappaFormula, OracleFOFormula.realize_and, OracleFOFormula.realize_ofWordFO,
      realize_kindPred,
            OracleFOFormula.realize_ex, WordFOFormula.realize_ltOfAdd,
      realize_oracleOpenWMFormula hρ hR, OracleFOFormula.realize_rename,
        kappaRel_succ,
      Matrix.cons_val_zero, Matrix.cons_val]
    constructor
    · rintro ⟨hx, hy, x₁, y₁, hlt1, hlt2, hop1, hop2, hrec⟩
      have hcomp : Fin.snoc (Fin.snoc ![x, x', y', y] x₁) y₁ ∘ ![4, 1, 2, 5] =
          ![x₁, x', y', y₁] := by funext k; fin_cases k <;> rfl
      rw [hcomp, ih x₁ y₁] at hrec
      exact ⟨hx, hy, x₁, y₁, hlt1, hlt2, hop1, hop2, hrec⟩
    · rintro ⟨hx, hy, x₁, y₁, hlt1, hlt2, hop1, hop2, hrec⟩
      refine ⟨hx, hy, x₁, y₁, hlt1, hlt2, hop1, hop2, ?_⟩
      have hcomp : Fin.snoc (Fin.snoc ![x, x', y', y] x₁) y₁ ∘ ![4, 1, 2, 5] =
          ![x₁, x', y', y₁] := by funext k; fin_cases k <;> rfl
      rw [hcomp, ih x₁ y₁]
      exact hrec

/-- `OracleFOFormula` version of `chainFormula` (`chainRel`). -/
noncomputable def oracleChainFormula (πs : List (OracleFOFormula α ι 4))
    (ρ : OracleFOFormula α ι 2) : List ℕ → OracleFOFormula α ι 2
  | [] => .falsum
  | [m] =>
      .ex (.ex (OracleFOFormula.and ((oracleKappaFormula V ρ m).rename ![0, 2, 3, 1])
        (oracleOpenWMFormula ρ 2 3)))
  | m :: m' :: rest =>
      .ex (.ex (.ex (.ex
        (OracleFOFormula.and ((oracleKappaFormula V ρ m).rename ![0, 2, 5, 1])
          (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 2 3))
            (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 4 5))
              (OracleFOFormula.and
                (.ex (.ex (OracleFOFormula.and
                  (OracleFOFormula.ofWordFO (WordFOFormula.succOfAdd 2 6))
                  (OracleFOFormula.and
                    (OracleFOFormula.ofWordFO (WordFOFormula.succOfAdd 7 5))
                    (OracleFOFormula.listOr (πs.map fun πf => πf.rename ![6, 3, 4, 7]))))))
                ((oracleChainFormula πs ρ (m' :: rest)).rename ![3, 4]))))))))

theorem isOracleFOArb_oracleChainFormula {πs : List (OracleFOFormula α ι 4)}
    (hπs : ∀ φ ∈ πs, φ.IsOracleFOArb) {ρ : OracleFOFormula α ι 2} (hρ : ρ.IsOracleFOArb)
    (ds : List ℕ) : (oracleChainFormula V πs ρ ds).IsOracleFOArb := by
  induction ds with
  | nil => trivial
  | cons m rest ih =>
    cases rest with
    | nil =>
      exact OracleFOFormula.isOracleFOArb_and
        ((isOracleFOArb_oracleKappaFormula V hρ m).rename _)
        (isOracleFOArb_oracleOpenWMFormula hρ _ _)
    | cons m' rest' =>
      refine OracleFOFormula.isOracleFOArb_and
        ((isOracleFOArb_oracleKappaFormula V hρ m).rename _)
        (OracleFOFormula.isOracleFOArb_and
          (OracleFOFormula.isOracleFOArb_ofWordFO (WordFOFormula.isFOPlus_ltOfAdd _ _).isFOArb)
          (OracleFOFormula.isOracleFOArb_and
            (OracleFOFormula.isOracleFOArb_ofWordFO (WordFOFormula.isFOPlus_ltOfAdd _ _).isFOArb)
            (OracleFOFormula.isOracleFOArb_and
              (OracleFOFormula.isOracleFOArb_and
                (OracleFOFormula.isOracleFOArb_ofWordFO
                  (WordFOFormula.isFOPlus_succOfAdd _ _).isFOArb)
                (OracleFOFormula.isOracleFOArb_and
                  (OracleFOFormula.isOracleFOArb_ofWordFO
                    (WordFOFormula.isFOPlus_succOfAdd _ _).isFOArb)
                  (OracleFOFormula.isOracleFOArb_listOr ?_)))
              (ih.rename _))))
      intro ψ hψ
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
      exact (hπs φ hφ).rename _

theorem realize_oracleChainFormula {w : List α} {M : Fin w.length → Fin w.length → Prop}
    {O : ι → Language (Option α)}
    {π : (syntacticExtAlgebra V L).O → (w : List α) →
      Fin w.length → Fin w.length → Fin w.length → Fin w.length → Prop}
    {πs : List (OracleFOFormula α ι 4)} (hπs_arb : ∀ φ ∈ πs, φ.IsOracleFOArb)
    (hπs_iff : ∀ (a x₁ y₁ b : Fin w.length),
      (∃ φ ∈ πs, φ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) O ![a, x₁, y₁, b]) ↔
      (∃ e : (syntacticExtAlgebra V L).O,
        IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e ∧ π e w a x₁ y₁ b))
    {ρ : OracleFOFormula α ι 2} (hρ : ρ.IsOracleFOArb)
    {R : Fin w.length → Fin w.length → Prop}
    (hR : ∀ a b : Fin w.length,
      ρ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) O ![a, b] ↔ R a b)
    (ds : List ℕ) (x y : Fin w.length) :
    (oracleChainFormula V πs ρ ds).Realize (fun k : Fin w.length => w[k]) M O ![x, y] ↔
      chainRel V L π w R ds x y := by
  induction ds generalizing x y with
  | nil => rfl
  | cons m rest ih =>
    cases rest with
    | nil =>
      simp only [oracleChainFormula,
            OracleFOFormula.realize_ex, OracleFOFormula.realize_and,
        OracleFOFormula.realize_rename, realize_oracleOpenWMFormula hρ hR,
          chainRel_singleton]
      refine exists_congr fun x' => exists_congr fun y' => and_congr ?_ Iff.rfl
      have hcomp : Fin.snoc (Fin.snoc ![x, y] x') y' ∘ ![0, 2, 3, 1] = ![x, x', y', y] := by
        funext k; fin_cases k <;> rfl
      rw [hcomp]
      exact realize_oracleKappaFormula V hρ hR m x x' y' y
    | cons m' rest' =>
      simp only [oracleChainFormula,
            OracleFOFormula.realize_ex, OracleFOFormula.realize_and,
        OracleFOFormula.realize_rename, OracleFOFormula.realize_ofWordFO,
        WordFOFormula.realize_ltOfAdd, WordFOFormula.realize_succOfAdd,
        OracleFOFormula.realize_listOr, List.mem_map,
          chainRel_cons_cons]
      refine exists_congr fun x' => exists_congr fun x₁ => exists_congr fun y₁ =>
        exists_congr fun y' => ?_
      have hcK : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![x, y] x') x₁) y₁) y' ∘ ![0, 2, 5, 1] =
          ![x, x', y', y] := by funext k; fin_cases k <;> rfl
      have hcC : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![x, y] x') x₁) y₁) y' ∘ ![3, 4] =
          ![x₁, y₁] := by funext k; fin_cases k <;> rfl
      rw [hcK, hcC, realize_oracleKappaFormula V hρ hR m x x' y' y, ih x₁ y₁]
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl)))
      constructor
      · rintro ⟨a, b, ha, hb, _, ⟨φ, hφ, rfl⟩, hφr⟩
        rw [OracleFOFormula.realize_rename,
          OracleFOFormula.realize_indep_match (hπs_arb φ hφ) (M₂ := fun _ _ => False)] at hφr
        have hcP : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![x, y] x') x₁) y₁)
            y') a) b ∘ ![6, 3, 4, 7] = ![a, x₁, y₁, b] := by funext k; fin_cases k <;> rfl
        rw [hcP] at hφr
        obtain ⟨e, hreach, hπe⟩ := (hπs_iff a x₁ y₁ b).mp ⟨φ, hφ, hφr⟩
        exact ⟨e, hreach, a, b, ha, hb.symm, hπe⟩
      · rintro ⟨e, hreach, a, b, ha, hb, hπe⟩
        obtain ⟨φ, hφ, hφr⟩ := (hπs_iff a x₁ y₁ b).mpr ⟨e, hreach, hπe⟩
        refine ⟨a, b, ha, hb.symm, _, ⟨φ, hφ, rfl⟩, ?_⟩
        rw [OracleFOFormula.realize_rename,
          OracleFOFormula.realize_indep_match (hπs_arb φ hφ) (M₂ := fun _ _ => False)]
        have hcP : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![x, y] x') x₁) y₁)
            y') a) b ∘ ![6, 3, 4, 7] = ![a, x₁, y₁, b] := by funext k; fin_cases k <;> rfl
        rw [hcP]; exact hφr

mutual
  /-- `OracleFOFormula` version of $\mu_d(x, y)$. -/
  noncomputable def oracleMuFormula (budget : ℕ) (πs : List (OracleFOFormula α ι 4)) :
      ℕ → OracleFOFormula α ι 2
    | 0 =>
        OracleFOFormula.ofWordFO
          (WordFOFormula.and (WordFOFormula.leOfAdd 0 1)
            (WordFOFormula.all (.imp (WordFOFormula.and (WordFOFormula.leOfAdd 0 2)
              (WordFOFormula.leOfAdd 2 1)) (kindPred V .int 2))))
    | d + 1 =>
        let up := oracleMuUpFormula budget πs (d + 1)
        OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 0 1))
          (OracleFOFormula.all (.imp
            (OracleFOFormula.ofWordFO
              (WordFOFormula.and (WordFOFormula.leOfAdd 0 2) (WordFOFormula.leOfAdd 2 1)))
            (OracleFOFormula.or (OracleFOFormula.ofWordFO (kindPred V .int 2))
              (.ex (OracleFOFormula.and
                (OracleFOFormula.ofWordFO
                  (WordFOFormula.and (WordFOFormula.leOfAdd 0 3) (WordFOFormula.leOfAdd 3 1)))
                (OracleFOFormula.or
                  (OracleFOFormula.and
                    (OracleFOFormula.ofWordFO
                      (WordFOFormula.and (kindPred V .call 2)
                        (kindPred V .ret 3)))
                    (up.rename ![2, 3]))
                  (OracleFOFormula.and
                    (OracleFOFormula.ofWordFO
                      (WordFOFormula.and (kindPred V .call 3)
                        (kindPred V .ret 2)))
                    (up.rename ![3, 2]))))))))

  /-- `OracleFOFormula` version of $\mu_d^\uparrow(x, y)$. -/
  noncomputable def oracleMuUpFormula (budget : ℕ) (πs : List (OracleFOFormula α ι 4)) :
      ℕ → OracleFOFormula α ι 2
    | 0 => .falsum
    | d + 1 =>
        OracleFOFormula.listOr ((validChainShapes budget).map fun ds =>
          oracleChainFormula V πs (oracleMuFormula budget πs d) ds)
end

theorem isOracleFOArb_oracleMu_aux (budget : ℕ) {πs : List (OracleFOFormula α ι 4)}
    (hπs : ∀ φ ∈ πs, φ.IsOracleFOArb) (d : ℕ) :
    (oracleMuUpFormula V budget πs d).IsOracleFOArb ∧
    (oracleMuFormula V budget πs d).IsOracleFOArb := by
  induction d with
  | zero =>
    rw [oracleMuUpFormula, oracleMuFormula]
    refine ⟨trivial, OracleFOFormula.isOracleFOArb_ofWordFO ?_⟩
    refine (WordFOFormula.isFOPlus_and (WordFOFormula.isFOPlus_leOfAdd _ _)
      (WordFOFormula.isFOPlus_all ?_)).isFOArb
    exact ⟨WordFOFormula.isFOPlus_and (WordFOFormula.isFOPlus_leOfAdd _ _)
      (WordFOFormula.isFOPlus_leOfAdd _ _), isFOPlus_kindPred V _ _⟩
  | succ d ih =>
    have hup : (oracleMuUpFormula V budget πs (d + 1)).IsOracleFOArb := by
      rw [oracleMuUpFormula]
      apply OracleFOFormula.isOracleFOArb_listOr
      intro φ hφ
      obtain ⟨ds, _, rfl⟩ := List.mem_map.mp hφ
      exact isOracleFOArb_oracleChainFormula V hπs ih.2 ds
    refine ⟨hup, ?_⟩
    rw [oracleMuFormula]
    refine OracleFOFormula.isOracleFOArb_and
      (OracleFOFormula.isOracleFOArb_ofWordFO (WordFOFormula.isFOPlus_leOfAdd _ _).isFOArb)
      (OracleFOFormula.isOracleFOArb_all ⟨OracleFOFormula.isOracleFOArb_ofWordFO
          (WordFOFormula.isFOPlus_and (WordFOFormula.isFOPlus_leOfAdd _ _)
            (WordFOFormula.isFOPlus_leOfAdd _ _)).isFOArb, ?_⟩)
    exact OracleFOFormula.isOracleFOArb_or
      (OracleFOFormula.isOracleFOArb_ofWordFO (isFOPlus_kindPred V _ _).isFOArb)
      (OracleFOFormula.isOracleFOArb_and
        (OracleFOFormula.isOracleFOArb_ofWordFO
          (WordFOFormula.isFOPlus_and (WordFOFormula.isFOPlus_leOfAdd _ _)
            (WordFOFormula.isFOPlus_leOfAdd _ _)).isFOArb)
        (OracleFOFormula.isOracleFOArb_or
          (OracleFOFormula.isOracleFOArb_and
            (OracleFOFormula.isOracleFOArb_ofWordFO
              (WordFOFormula.isFOPlus_and (isFOPlus_kindPred V _ _)
                (isFOPlus_kindPred V _ _)).isFOArb)
            (hup.rename _))
          (OracleFOFormula.isOracleFOArb_and
            (OracleFOFormula.isOracleFOArb_ofWordFO
              (WordFOFormula.isFOPlus_and (isFOPlus_kindPred V _ _)
                (isFOPlus_kindPred V _ _)).isFOArb)
            (hup.rename _))))

theorem realize_oracleMu_aux (budget : ℕ) {O : ι → Language (Option α)}
    {π : (syntacticExtAlgebra V L).O → (w : List α) →
      Fin w.length → Fin w.length → Fin w.length → Fin w.length → Prop}
    {πs : List (OracleFOFormula α ι 4)} (hπs : ∀ φ ∈ πs, φ.IsOracleFOArb)
    (hπs_iff : ∀ (w : List α) (a x₁ y₁ b : Fin w.length),
      (∃ φ ∈ πs, φ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) O ![a, x₁, y₁, b]) ↔
      (∃ e : (syntacticExtAlgebra V L).O,
        IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e ∧ π e w a x₁ y₁ b))
    (d : ℕ) (w : List α) :
    (∀ x y : Fin w.length,
      (oracleMuUpFormula V budget πs d).Realize (fun k : Fin w.length => w[k])
        (fun _ _ => False) O ![x, y] ↔ approxRelUp V L budget π w d x y) ∧
    (∀ x y : Fin w.length,
      (oracleMuFormula V budget πs d).Realize (fun k : Fin w.length => w[k])
        (fun _ _ => False) O ![x, y] ↔ approxRel V L budget π w d x y) := by
  induction d with
  | zero =>
    refine ⟨fun _ _ => by rw [oracleMuUpFormula, approxRelUp]; rfl, fun x y => ?_⟩
    rw [oracleMuFormula, approxRel]
    simp only [OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_and,
      WordFOFormula.realize_leOfAdd, WordFOFormula.realize_all,
            WordFOFormula.realize_imp,
      realize_kindPred, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine and_congr Iff.rfl (forall_congr' fun z => ?_)
    have h1 : Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 0 = x := rfl
    have h2 : Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 1 = y := rfl
    have h3 : Fin.snoc (α := fun _ => Fin w.length) ![x, y] z 2 = z := rfl
    rw [h1, h2, h3, and_imp]; rfl
  | succ d ih =>
    have hfo_d := (isOracleFOArb_oracleMu_aux V budget hπs d).2
    have hup : ∀ x y : Fin w.length,
        (oracleMuUpFormula V budget πs (d + 1)).Realize (fun k : Fin w.length => w[k])
          (fun _ _ => False) O ![x, y] ↔ approxRelUp V L budget π w (d + 1) x y := by
      intro x y
      rw [oracleMuUpFormula, approxRelUp]
      simp only [OracleFOFormula.realize_listOr, List.mem_map]
      constructor
      · rintro ⟨_, ⟨ds, hds, rfl⟩, hch⟩
        exact ⟨ds, hds,
          (realize_oracleChainFormula V L hπs (hπs_iff w) hfo_d ih.2 ds x y).mp hch⟩
      · rintro ⟨ds, hds, hch⟩
        exact ⟨_, ⟨ds, hds, rfl⟩,
          (realize_oracleChainFormula V L hπs (hπs_iff w) hfo_d ih.2 ds x y).mpr hch⟩
    refine ⟨hup, fun x y => ?_⟩
    rw [oracleMuFormula, approxRel]
    simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_ofWordFO,
      WordFOFormula.realize_leOfAdd, OracleFOFormula.realize_all,
            OracleFOFormula.realize_imp, OracleFOFormula.realize_ex,
      WordFOFormula.realize_and, OracleFOFormula.realize_or, realize_kindPred,
      OracleFOFormula.realize_rename, Matrix.cons_val_zero, Matrix.cons_val_one]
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
    tauto

end OracleApprox

/-- **Oracle-aided approximate matching for WLS VPLs** (`longversion.tex:6235–6240`):
for every weakly length-synchronous VPL `L`, there exists a match-free `OracleFOFormula`
`μ : OracleFOFormula α (NonSyncReachableO V L) 2` defining an approximate matching relative to `L`
using the oracle family `fun z => langMe V L z.1`. -/
theorem approxMatching_oracle_of_wls {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α}
    (hvpl : IsVPL V L) (hwls : IsWeaklyLengthSynchronousVPL V L) :
    ∃ μ : OracleFOFormula α (NonSyncReachableO V L) 2, μ.IsOracleFOArb ∧
      IsApproxMatching V L
        (fun w i j =>
          μ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False)
            (fun z => langMe V L z.1) ![i, j]) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨_, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
  have : Fintype (syntacticExtAlgebra V L).O := Fintype.ofFinite _
  obtain ⟨dL, hdL⟩ := bounded_nestingDepth_of_weaklyLengthSynchronous hvpl hwls
  let O : NonSyncReachableO V L → Language (Option α) := fun z => langMe V L z.1
  have hpi_ex : ∀ e : (syntacticExtAlgebra V L).O,
      ∃ φ : OracleFOFormula α (NonSyncReachableO V L) 4, φ.IsOracleFOArb ∧
        (IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e →
          ∀ (w : List α) (i i' j' j : Fin w.length),
            i.val ≤ i'.val → i'.val < j'.val → j'.val ≤ j.val →
            let u := (w.drop i.val).take (i'.val - i.val + 1)
            let v := (w.drop j'.val).take (j.val - j'.val + 1)
            (φ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) O ![i, i', j', j] →
              WellMatched V (u ++ v)) ∧
            (∀ hwm : WellMatched V (u ++ v),
              0 < heightDelta V u →
              (⟨u, v, hwm⟩ : Context V) ∈ stabCtx (syntacticHom V L) e →
              φ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) O ![i, i', j', j])) := by
    intro e
    by_cases hr : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e
    · by_cases hls : IsLengthSynchronousSet (stabCtx (syntacticHom V L) e)
      · obtain ⟨φ, hφ, hspec⟩ := synchronous_element_matching hvpl hwls hr hls
        refine ⟨OracleFOFormula.ofWordFO φ, OracleFOFormula.isOracleFOArb_ofWordFO hφ.isFOArb,
          fun _ w i i' j' j h1 h2 h3 => ?_⟩
        simpa only [OracleFOFormula.realize_ofWordFO] using hspec w i i' j' j h1 h2 h3
      · refine ⟨.oracle4 ⟨e, hr, hls⟩ 0 1 2 3, trivial, fun _ w i i' j' j h1 h2 h3 => ?_⟩
        have hofFn : List.ofFn (fun k : Fin w.length => w[k]) = w :=
          List.ext_getElem (by simp) fun t _ _ => by simp
        simp only [
            OracleFOFormula.realize_oracle4,
              hofFn, O,
                Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        constructor
        · rintro ⟨_, _, _, ⟨c, hc_eq, _, _⟩⟩
          have hlen_u : ((w.drop i.val).take (i'.val - i.val + 1)).length = c.left.length := by
            by_contra hne
            let u := (w.drop i.val).take (i'.val - i.val + 1)
            let v := (w.drop j'.val).take (j.val - j'.val + 1)
            have hc' : u.map some ++ [none] ++ v.map some =
                c.left.map some ++ [none] ++ c.right.map some := hc_eq
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hg := congrArg (fun l => l[u.length]?) hc'
              have hl : (u.map some ++ [none] ++ v.map some)[u.length]? = some none := by
                rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
              have hr : (c.left.map some ++ [none] ++ c.right.map some)[u.length]? =
                  some (some c.left[u.length]) := by
                rw [List.append_assoc,
                  List.getElem?_append_left (by rw [List.length_map]; exact hlt),
                  List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl
              rw [hl, hr] at hg; cases hg
            · have hg := congrArg (fun l => l[c.left.length]?) hc'
              have hl : (u.map some ++ [none] ++ v.map some)[c.left.length]? =
                  some (some u[c.left.length]) := by
                rw [List.append_assoc,
                  List.getElem?_append_left (by rw [List.length_map]; exact hgt),
                  List.getElem?_map, List.getElem?_eq_getElem hgt]; rfl
              have hr : (c.left.map some ++ [none] ++ c.right.map some)[c.left.length]? =
                  some none := by
                rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
              rw [hl, hr] at hg; cases hg
          rw [List.append_assoc, List.append_assoc] at hc_eq
          have ⟨hL, hR⟩ := List.append_inj hc_eq
            (by rw [List.length_map, List.length_map]; exact hlen_u)
          have hu_eq : (w.drop i.val).take (i'.val - i.val + 1) = c.left :=
            List.map_injective_iff.mpr (Option.some_injective α) hL
          have hv_eq : (w.drop j'.val).take (j.val - j'.val + 1) = c.right :=
            List.map_injective_iff.mpr (Option.some_injective α) (List.cons.inj hR).2
          rw [hu_eq, hv_eq]; exact c.wellMatched
        · intro hwm hd hstab
          exact ⟨h1, h2, h3, ⟨⟨_, _, hwm⟩, rfl, by rwa [Context.delta_eq], hstab⟩⟩
    · exact ⟨.falsum, trivial, fun h => absurd h hr⟩
  choose πForm hπForm_arb hπForm_spec using hpi_ex
  let π : (syntacticExtAlgebra V L).O → (w : List α) →
      Fin w.length → Fin w.length → Fin w.length → Fin w.length → Prop :=
    fun e w a x₁ y₁ b =>
      (πForm e).Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) O ![a, x₁, y₁, b]
  have hπ_spec : ApproxPredSpec π := fun e hreach => hπForm_spec e hreach
  let reachList : List (syntacticExtAlgebra V L).O :=
    (Finset.univ.filter fun e =>
      IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e).toList
  let πs : List (OracleFOFormula α (NonSyncReachableO V L) 4) := reachList.map πForm
  have hπs_arb : ∀ φ ∈ πs, φ.IsOracleFOArb := by
    intro φ hφ
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hφ
    exact hπForm_arb e
  have hπs_iff : ∀ (w : List α) (a x₁ y₁ b : Fin w.length),
      (∃ φ ∈ πs, φ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) O ![a, x₁, y₁, b]) ↔
      (∃ e : (syntacticExtAlgebra V L).O,
        IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e ∧ π e w a x₁ y₁ b) := by
    intro w a x₁ y₁ b
    simp only [πs, reachList, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨e, hr, rfl⟩, h⟩ => ⟨e, hr, h⟩, fun ⟨e, hr, h⟩ => ⟨πForm e, ⟨e, hr, rfl⟩, h⟩⟩
  let budget := 3 * Nat.card (syntacticExtAlgebra V L).O
  let μ := oracleMuUpFormula V budget πs dL
  have hμ_arb : μ.IsOracleFOArb := (isOracleFOArb_oracleMu_aux V budget hπs_arb dL).1
  have happrox := approxRelUp_isApproxMatching hvpl hdL hπ_spec budget le_rfl
  refine ⟨μ, hμ_arb, ?_⟩
  have hrel_eq : (fun (w : List α) (i j : Fin w.length) =>
      μ.Realize (fun k : Fin w.length => w[k]) (fun _ _ => False) O ![i, j]) =
      (fun w => approxRelUp V L budget π w dL) := by
    funext w i j
    exact propext ((realize_oracleMu_aux V L budget hπs_arb hπs_iff dL w).1 i j)
  rwa [hrel_eq]

/-! ### Unconditional Lemma `lemma reduction element` (`longversion.tex:3366`) -/

/-- For any weakly length-synchronous VPL `L` and fixed prefix/suffix lengths `pLen, sLen`,
checking `W ∈ L` AND that the interior slice `W[pLen .. |W| - sLen - 1]` is well-matched reduces
in constant depth to `L`. -/
private theorem sliceWellMatched_and_mem_cdReduces {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α}
    (hvpl : IsVPL V L) (hwls : IsWeaklyLengthSynchronousVPL V L)
    (Eα : AlphabetEncoding α) (pLen sLen : ℕ) :
    CDReduces Eα Eα
      ({ W : List α | W ∈ L ∧ pLen + sLen ≤ W.length ∧
          WellMatched V ((W.drop pLen).take (W.length - pLen - sLen)) } : Language α) L := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨_, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
  have : Fintype (syntacticExtAlgebra V L).O := Fintype.ofFinite _
  let Z := NonSyncReachableO V L
  let _ : Fintype Z := Subtype.fintype _
  let O : Z → Language (Option α) := fun z => langMe V L z.1
  let Eopt : AlphabetEncoding (Option α) := canonicalEncoding (Option α)
  let Esum : AlphabetEncoding (Z ⊕ Option α) := canonicalEncoding (Z ⊕ Option α)
  obtain ⟨μ, hμ_arb, hμ_approx⟩ := approxMatching_oracle_of_wls hvpl hwls
  have hO_red : CDReduces Esum Eα (disjointUnionLang O) L :=
    disjointUnionLang_cdReduces_of_forall Eopt Esum Eα O L fun z =>
      langMe_cdReduces_L hvpl hwls Eopt Eα z.2.1
  -- Sentence checking `W.length = pLen + sLen` or `pLen + sLen < W.length` and `wmFactorFormula`
  -- holds on `[pLen, W.length - sLen - 1]` under `matchRel`.
  let eqLenF : OracleFOFormula α Z 0 :=
    if pLen + sLen = 0 then OracleFOFormula.not (.ex OracleFOFormula.top)
    else .ex (OracleFOFormula.and
      (.numPred (fun f => f 0 = pLen + sLen) ![0])
      (OracleFOFormula.not (.ex (.numPred (fun f => f 0 < f 1) ![0, 1]))))
  let gtLenF : OracleFOFormula α Z 0 :=
    .ex (.ex (OracleFOFormula.and
      (.numPred (fun f => f 0 = pLen + 1) ![0])
      (OracleFOFormula.and
        (.ex (OracleFOFormula.and
          (.numPred (fun f => f 0 + sLen = f 1) ![1, 2])
          (OracleFOFormula.not (.ex (.numPred (fun f => f 0 < f 1) ![2, 3])))))
        (OracleFOFormula.ofWordFO (wmFactorFormula V 0 1)))))
  let ψ : OracleFOFormula α Z 0 := OracleFOFormula.substMatch μ (OracleFOFormula.or eqLenF gtLenF)
  have hψ_arb : ψ.IsOracleFOArb := OracleFOFormula.isOracleFOArb_substMatch hμ_arb _
  have hψ_red : CDReduces Eα Eα (ψ.language O) L :=
    (OracleFOFormula.cdReduces_of_oracleFO Eα Esum O ψ hψ_arb).trans hO_red
  have heq_lang : ({ W : List α | W ∈ L ∧ pLen + sLen ≤ W.length ∧
        WellMatched V ((W.drop pLen).take (W.length - pLen - sLen)) } : Language α) =
      L ⊓ ψ.language O := by
    ext W
    change (W ∈ L ∧ pLen + sLen ≤ W.length ∧
        WellMatched V ((W.drop pLen).take (W.length - pLen - sLen))) ↔
      W ∈ L ∧ ψ.Realize (fun i : Fin W.length => W[i]) (fun _ _ => False) O Fin.elim0
    dsimp only [ψ]
    rw [OracleFOFormula.realize_substMatch (M := fun i j =>
        μ.Realize (fun k : Fin W.length => W[k]) (fun _ _ => False) O ![i, j])
      (fun _ _ => Iff.rfl)]
    refine ⟨fun ⟨hWL, hlen, hwm⟩ => ⟨hWL, ?_⟩, fun ⟨hWL, hreal⟩ => ⟨hWL, ?_⟩⟩
    · have hM_eq : (fun i j =>
          μ.Realize (fun k => W[k]) (fun _ _ => False) O ![i, j]) = matchingRel V W :=
        hμ_approx.1 W hWL
      rw [hM_eq]
      simp only [OracleFOFormula.realize_or]
      by_cases hzero : W.length = pLen + sLen
      · left
        dsimp only [eqLenF]
        split_ifs with hps0
        · simp only [OracleFOFormula.realize_not,
                OracleFOFormula.realize_ex, not_exists]
          intro i; exact absurd i.isLt (by omega)
        · simp only [
          OracleFOFormula.realize_numPred,
              OracleFOFormula.realize_ex, OracleFOFormula.realize_and,
            OracleFOFormula.realize_not, Matrix.cons_val_zero, Matrix.cons_val_one, not_exists]
          refine ⟨⟨W.length - 1, by omega⟩, by change (W.length - 1) + 1 = pLen + sLen; omega,
            fun k hlt => ?_⟩
          have := k.isLt; change (W.length - 1) + 1 < k.val + 1 at hlt; omega
      · right
        have hlt_len : pLen + sLen < W.length := by omega
        let lo : Fin W.length := ⟨pLen, by omega⟩
        let hi : Fin W.length := ⟨W.length - sLen - 1, by omega⟩
        let last : Fin W.length := ⟨W.length - 1, by omega⟩
        have hpart := wellMatched_slice_matchingRel_partners (w := W) (x := lo) (y := hi)
          (by dsimp only [lo, hi]; omega) (by
            simpa [lo, hi, show W.length - sLen - 1 - pLen + 1 =
              W.length - pLen - sLen by omega] using hwm)
        simp only [gtLenF,
          OracleFOFormula.realize_numPred,
              OracleFOFormula.realize_ex, OracleFOFormula.realize_and,
          OracleFOFormula.realize_not, OracleFOFormula.realize_ofWordFO, realize_wmFactorFormula,
          Matrix.cons_val_zero, Matrix.cons_val_one, not_exists]
        have hs2_0 : Fin.snoc (α := fun _ => Fin W.length)
            (Fin.snoc (Fin.elim0 : Fin 0 → Fin W.length) lo) hi 0 = lo := rfl
        have hs2_1 : Fin.snoc (α := fun _ => Fin W.length)
            (Fin.snoc (Fin.elim0 : Fin 0 → Fin W.length) lo) hi 1 = hi := rfl
        have hs3_1 : Fin.snoc (α := fun _ => Fin W.length)
            (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin W.length) lo) hi) last 1 = hi := rfl
        have hs3_2 : Fin.snoc (α := fun _ => Fin W.length)
            (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin W.length) lo) hi) last 2 = last := rfl
        refine ⟨lo, hi, by rw [hs2_0], ⟨last, ?_, fun k hk => ?_⟩, ?_⟩
        · rw [hs3_1, hs3_2]; dsimp only [hi, last]; omega
        · have hs4_2 : Fin.snoc (α := fun _ => Fin W.length)
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin W.length) lo) hi) last) k 2 =
              last := rfl
          have hs4_3 : Fin.snoc (α := fun _ => Fin W.length)
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin W.length) lo) hi) last) k 3 =
              k := rfl
          rw [hs4_2, hs4_3] at hk; dsimp only [last] at hk; have := k.isLt; omega
        · rw [hs2_0, hs2_1]
          exact ⟨by dsimp only [lo, hi]; omega, hpart.1, hpart.2⟩
    · have hM_sub := hμ_approx.2 W
      simp only [OracleFOFormula.realize_or] at hreal
      rcases hreal with heqF | hgtF
      · dsimp only [eqLenF] at heqF
        split_ifs at heqF with hps0
        · simp only [OracleFOFormula.realize_not,
                OracleFOFormula.realize_ex,
            OracleFOFormula.realize_top, not_exists] at heqF
          have hW0 : W.length = 0 := by
            by_contra hne; exact heqF ⟨0, Nat.pos_of_ne_zero hne⟩ trivial
          refine ⟨by omega, ?_⟩
          rw [show W.length - pLen - sLen = 0 by omega, List.take_zero]; exact .nil
        · simp only [
          OracleFOFormula.realize_numPred,
              OracleFOFormula.realize_ex, OracleFOFormula.realize_and,
            OracleFOFormula.realize_not, Matrix.cons_val_zero, Matrix.cons_val_one,
            not_exists] at heqF
          obtain ⟨i, hi_eq, hmax⟩ := heqF
          have hi_last : i.val + 1 = W.length := by
            by_contra hne
            have hlt : i.val + 1 < W.length := by have := i.isLt; omega
            exact hmax ⟨i.val + 1, hlt⟩ (by change i.val + 1 < (i.val + 1) + 1; omega)
          have hWlen : W.length = pLen + sLen := by
            change i.val + 1 = pLen + sLen at hi_eq; omega
          refine ⟨by omega, ?_⟩
          rw [show W.length - pLen - sLen = 0 by omega, List.take_zero]; exact .nil
      · simp only [gtLenF,
        OracleFOFormula.realize_numPred,
            OracleFOFormula.realize_ex, OracleFOFormula.realize_and,
          OracleFOFormula.realize_not, OracleFOFormula.realize_ofWordFO, realize_wmFactorFormula,
          Matrix.cons_val_zero, Matrix.cons_val_one, not_exists] at hgtF
        obtain ⟨lo, hi, hlo_eq, ⟨last, hlast_eq, hmax⟩, hle, hcall, hret⟩ := hgtF
        have hlo_val : lo.val = pLen := by
          change lo.val + 1 = pLen + 1 at hlo_eq; omega
        have hlast_val : last.val + 1 = W.length := by
          by_contra hne
          have hlt : last.val + 1 < W.length := by have := last.isLt; omega
          exact hmax ⟨last.val + 1, hlt⟩ (by change last.val + 1 < (last.val + 1) + 1; omega)
        have hhi_val : hi.val + 1 + sLen = W.length := by
          change hi.val + 1 + sLen = last.val + 1 at hlast_eq; omega
        have hlo_le_hi : lo.val ≤ hi.val := hle
        have hwm_sl := (matchingRel_eq_on_slice hM_sub hlo_le_hi hcall hret).1
        refine ⟨by omega, ?_⟩
        simpa [hlo_val, show hi.val - pLen + 1 = W.length - pLen - sLen by omega] using hwm_sl
  rw [heq_lang]
  exact CDReduces.inter (CDReducesBool.refl _) hψ_red

/-- **Lemma `lemma reduction element`** (`longversion.tex:3366`, first point):
for every VPL $L \subseteq \Sigma^\triangle$ and every $\varphi_L(L)$-reachable $r \in R_L$,
$\varphi_L^{-1}(r) \le_{\mathrm{cd}} L$. -/
theorem preimageR_cdReduces {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α} (Eα : AlphabetEncoding α)
    (hvpl : IsVPL V L) {r : SyntacticR V L}
    (hr : IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L) r) :
    CDReduces Eα Eα (preimageR V L r) L := by
  by_cases hwls : IsWeaklyLengthSynchronousVPL V L
  · classical
    have hLwm : ∀ w ∈ L, WellMatched V w := fun _ hw => hvpl.wellMatched hw
    obtain ⟨hfinR, _⟩ := finite_syntacticR_of_isVPL hvpl
    have : Fintype (SyntacticR V L) := Fintype.ofFinite _
    obtain ⟨w_r, hwr⟩ := (syntacticHom_surjective V L).1 r
    obtain ⟨e_acc, w_acc, hw_accL, he_acc⟩ := hr
    obtain ⟨c_r, hcr⟩ := (syntacticHom_surjective V L).2 e_acc
    have hcr_acc : (c_r.apply w_r).val ∈ L := by
      obtain ⟨_, F, hF⟩ := syntacticHom_recognizes hLwm
      rw [hF, ← (syntacticHom V L).map_apply, hcr, hwr, ← he_acc, ← hF]
      exact hw_accL
    -- Guard language: `c_r.left ++ w ++ c_r.right ∈ L` AND `WellMatched V w`.
    let K : Language α :=
      { W | W ∈ L ∧ c_r.left.length + c_r.right.length ≤ W.length ∧
          WellMatched V ((W.drop c_r.left.length).take
            (W.length - c_r.left.length - c_r.right.length)) }
    have hK_red : CDReduces Eα Eα K L :=
      sliceWellMatched_and_mem_cdReduces hvpl hwls Eα c_r.left.length c_r.right.length
    let Lguard : Language α :=
      { w | c_r.left ++ w ++ c_r.right ∈ L ∧ WellMatched V w }
    have hguard_red : CDReduces Eα Eα Lguard L := by
      refine (CDReduces.of_uniformHom Eα Eα c_r.left c_r.right 1 (fun a => [a]) (fun _ => rfl)
        fun w => ?_).trans hK_red
      have hfm : w.flatMap (fun a => [a]) = w := by
        induction w with | nil => rfl | cons a t ih => simp [List.flatMap_cons, ih]
      rw [hfm]
      have hslice : ((c_r.left ++ w ++ c_r.right).drop c_r.left.length).take
          ((c_r.left ++ w ++ c_r.right).length - c_r.left.length - c_r.right.length) = w := by
        rw [List.append_assoc, List.drop_left]
        simp
      change (c_r.left ++ w ++ c_r.right ∈ L ∧ WellMatched V w) ↔
        (c_r.left ++ w ++ c_r.right ∈ L ∧
          c_r.left.length + c_r.right.length ≤ (c_r.left ++ w ++ c_r.right).length ∧
          WellMatched V (((c_r.left ++ w ++ c_r.right).drop c_r.left.length).take
            ((c_r.left ++ w ++ c_r.right).length - c_r.left.length - c_r.right.length)))
      rw [hslice, List.length_append, List.length_append]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    -- Distinguishing contexts for all `r' ≠ r`.
    have hdist : ∀ r' : SyntacticR V L, r' ≠ r →
        ∃ c : Context V, ((c.apply w_r).val ∈ L) ↔
          ∀ u : WellMatchedWord V, (syntacticHom V L).toFunR u = r' → (c.apply u).val ∉ L := by
      intro r' hne
      obtain ⟨w', hw'⟩ := (syntacticHom_surjective V L).1 r'
      have hnot : ¬ ∀ c : Context V, (c.apply w_r).val ∈ L ↔ (c.apply w').val ∈ L := fun hall =>
        hne (hw'.symm.trans (((syntacticHom_toFunR_eq_iff hLwm).mpr hall).symm.trans hwr))
      push Not at hnot
      obtain ⟨c, hc⟩ := hnot
      refine ⟨c, ?_⟩
      have hiff : ∀ u : WellMatchedWord V, (syntacticHom V L).toFunR u = r' →
          ((c.apply u).val ∈ L ↔ (c.apply w').val ∈ L) := fun u hu =>
        (syntacticHom_toFunR_eq_iff hLwm).mp (hu.trans hw'.symm) c
      constructor
      · intro h1 u hu; rw [hiff u hu]; tauto
      · intro h2; have := h2 w' hw'; tauto
    let S : Finset (SyntacticR V L) := Finset.univ.filter (· ≠ r)
    let pickCtx : ∀ r' : SyntacticR V L, r' ≠ r → Context V := fun r' hne =>
      Classical.choose (hdist r' hne)
    let A : SyntacticR V L → Language α := fun r' =>
      if hne : r' ≠ r then
        let c := pickCtx r' hne
        let Lw : Language α := { w | c.left ++ w ++ c.right ∈ L }
        if (c.apply w_r).val ∈ L then Lw else Lwᶜ
      else ⊤
    have hA_red : ∀ r' ∈ S, CDReduces Eα Eα (A r') L := by
      intro r' hr'
      have hne : r' ≠ r := (Finset.mem_filter.mp hr').2
      dsimp only [A]
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      let c := pickCtx r' hne
      have hwrap : CDReduces Eα Eα ({ w | c.left ++ w ++ c.right ∈ L } : Language α) L :=
        CDReduces.of_uniformHom Eα Eα c.left c.right 1 (fun a => [a]) (fun _ => rfl) fun w => by
          have hfm : w.flatMap (fun a => [a]) = w := by
            induction w with | nil => rfl | cons a t ih => simp [List.flatMap_cons, ih]
          rw [hfm]; rfl
      by_cases hwrL : (c.apply w_r).val ∈ L
      · simp only [c, hwrL, ↓reduceIte]; exact hwrap
      · simp only [c, hwrL, ↓reduceIte]; exact hwrap.compl
    have heq : preimageR V L r = Lguard ⊓ ({ w | ∀ r' ∈ S, w ∈ A r' } : Language α) := by
      ext w
      change (∃ hw : WellMatched V w, (syntacticHom V L).toFunR ⟨w, hw⟩ = r) ↔
        (c_r.left ++ w ++ c_r.right ∈ L ∧ WellMatched V w) ∧ ∀ r' ∈ S, w ∈ A r'
      constructor
      · rintro ⟨hwm, hfr⟩
        refine ⟨⟨?_, hwm⟩, fun r' hr' => ?_⟩
        · have hrel := (syntacticHom_toFunR_eq_iff hLwm).mp (hfr.trans hwr.symm) c_r
          simpa [Context.apply_val] using hrel.mpr hcr_acc
        · have hne : r' ≠ r := (Finset.mem_filter.mp hr').2
          dsimp only [A]; rw [dite_eq_left_of_eq_true (eq_true hne)]
          let c := pickCtx r' hne
          have hrel := (syntacticHom_toFunR_eq_iff hLwm).mp (hfr.trans hwr.symm) c
          by_cases hwrL : (c.apply w_r).val ∈ L
          · simp only [c, hwrL, ↓reduceIte]
            change c.left ++ w ++ c.right ∈ L
            simpa [Context.apply_val] using hrel.mpr hwrL
          · simp only [c, hwrL, ↓reduceIte]; intro hwL
            exact hwrL (hrel.mp (by simpa [Context.apply_val] using hwL))
      · rintro ⟨⟨_, hwm⟩, hall⟩
        refine ⟨hwm, ?_⟩
        by_contra hne
        have hr'_mem : (syntacticHom V L).toFunR ⟨w, hwm⟩ ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have hmem := hall _ hr'_mem
        dsimp only [A] at hmem; rw [dite_eq_left_of_eq_true (eq_true hne)] at hmem
        have hspec := Classical.choose_spec (hdist _ hne)
        let c := pickCtx _ hne
        by_cases hwrL : (c.apply w_r).val ∈ L
        · simp only [c, hwrL, ↓reduceIte] at hmem
          change c.left ++ w ++ c.right ∈ L at hmem
          exact hspec.mp hwrL ⟨w, hwm⟩ rfl (by simpa [c, pickCtx, Context.apply_val] using hmem)
        · simp only [c, hwrL, ↓reduceIte] at hmem
          apply hmem; by_contra hnotL; apply hwrL
          exact hspec.mpr fun u hu huL =>
            hnotL (by simpa [c, pickCtx, Context.apply_val] using
              ((syntacticHom_toFunR_eq_iff hLwm).mp hu c).mp huL)
    rw [heq]
    exact hguard_red.inter (CDReduces.biInter_finset S A L hA_red)
  · exact preimageR_cdReduces_of_not_wls Eα hvpl hwls r

/-- **Lemma `lemma reduction element`** (`longversion.tex:3366`, second point):
for every VPL $L \subseteq \Sigma^\triangle$ and every $\varphi_L(L)$-reachable $e \in O_L$,
$L_e \le_{\mathrm{cd}} L$. -/
theorem langOfElem_cdReduces {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α}
    (Eopt : AlphabetEncoding (Option α)) (Eα : AlphabetEncoding α)
    (hvpl : IsVPL V L) {e : (syntacticExtAlgebra V L).O}
    (he : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e) :
    CDReduces Eopt Eα (langOfElem V L e) L := by
  by_cases hwls : IsWeaklyLengthSynchronousVPL V L
  · classical
    have hLwm : ∀ w ∈ L, WellMatched V w := fun _ hw => hvpl.wellMatched hw
    obtain ⟨_, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
    have : Fintype (syntacticExtAlgebra V L).O := Fintype.ofFinite _
    obtain ⟨c_e, hce⟩ := (syntacticHom_surjective V L).2 e
    obtain ⟨r_acc, g_acc, w_acc, hw_accL, hacc⟩ := he
    obtain ⟨w_e, hwe⟩ := (syntacticHom_surjective V L).1 r_acc
    obtain ⟨χ_e, hχe⟩ := (syntacticHom_surjective V L).2 g_acc
    have hacc_L : (χ_e.apply (c_e.apply w_e)).val ∈ L := by
      obtain ⟨_, F, hF⟩ := syntacticHom_recognizes hLwm
      rw [hF, ← (syntacticHom V L).map_apply, ← (syntacticHom V L).map_apply,
        hχe, hce, hwe, ← hacc, ← hF]
      exact hw_accL
    -- Guard language via `sliceWellMatched_and_mem_cdReduces` + `CDReduces.of_markedContextWrap`.
    let K : Language α :=
      { W | W ∈ L ∧ χ_e.left.length + χ_e.right.length ≤ W.length ∧
          WellMatched V ((W.drop χ_e.left.length).take
            (W.length - χ_e.left.length - χ_e.right.length)) }
    have hK_red : CDReduces Eα Eα K L :=
      sliceWellMatched_and_mem_cdReduces hvpl hwls Eα χ_e.left.length χ_e.right.length
    let Lguard : Language (Option α) :=
      { w | ∃ u v : List α,
          w = u.map some ++ [none] ++ v.map some ∧ χ_e.left ++ u ++ w_e.val ++ v ++ χ_e.right ∈ K }
    have hguard_red : CDReduces Eopt Eα Lguard L :=
      (CDReduces.of_markedContextWrap Eopt Eα K χ_e.left w_e.val χ_e.right).trans hK_red
    have hsplit_eq : ∀ {u₁ v₁ u₂ v₂ : List α},
        u₁.map some ++ [none] ++ v₁.map some = u₂.map some ++ [none] ++ v₂.map some →
        u₁ = u₂ ∧ v₁ = v₂ := by
      intro u₁ v₁ u₂ v₂ h
      have hlen : u₁.length = u₂.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hg := congrArg (fun l => l[u₁.length]?) h
          have hl : (u₁.map some ++ [none] ++ v₁.map some)[u₁.length]? = some none := by
            rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
          have hr : (u₂.map some ++ [none] ++ v₂.map some)[u₁.length]? =
              some (some u₂[u₁.length]) := by
            rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
              List.getElem?_eq_getElem hlt]; rfl
          rw [hl, hr] at hg; cases hg
        · have hg := congrArg (fun l => l[u₂.length]?) h
          have hl : (u₁.map some ++ [none] ++ v₁.map some)[u₂.length]? =
              some (some u₁[u₂.length]) := by
            rw [List.append_assoc, List.getElem?_append_left (by simp [hgt]), List.getElem?_map,
              List.getElem?_eq_getElem hgt]; rfl
          have hr : (u₂.map some ++ [none] ++ v₂.map some)[u₂.length]? = some none := by
            rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
          rw [hl, hr] at hg; cases hg
      rw [List.append_assoc, List.append_assoc] at h
      have ⟨h1, h2⟩ := List.append_inj h (by simp [hlen])
      exact ⟨List.map_injective_iff.mpr (Option.some_injective α) h1,
        List.map_injective_iff.mpr (Option.some_injective α) (List.cons.inj h2).2⟩
    have hguard_ctx : ∀ w ∈ Lguard, ∃ c : Context V,
        w = c.left.map some ++ [none] ++ c.right.map some := by
      rintro w ⟨u, v, rfl, _, _, hwm_sl⟩
      have hsl : ((χ_e.left ++ u ++ w_e.val ++ v ++ χ_e.right).drop χ_e.left.length).take
          ((χ_e.left ++ u ++ w_e.val ++ v ++ χ_e.right).length - χ_e.left.length -
            χ_e.right.length) = u ++ w_e.val ++ v := by
        have h1 : χ_e.left ++ u ++ w_e.val ++ v ++ χ_e.right =
            χ_e.left ++ (u ++ w_e.val ++ v) ++ χ_e.right := by simp [List.append_assoc]
        rw [h1, List.append_assoc, List.drop_left, List.length_append, List.length_append,
          show χ_e.left.length + ((u ++ w_e.val ++ v).length + χ_e.right.length) -
            χ_e.left.length - χ_e.right.length = (u ++ w_e.val ++ v).length by omega,
          List.take_left]
      rw [hsl] at hwm_sl
      have hwm_uv : WellMatched V (u ++ v) := (wellMatched_insert_iff w_e.prop).mp hwm_sl
      exact ⟨⟨u, v, hwm_uv⟩, rfl⟩
    -- Distinguishing `(χ, z)` pairs for all `e' ≠ e`.
    have hdist : ∀ e' : (syntacticExtAlgebra V L).O, e' ≠ e →
        ∃ (χ : Context V) (z : WellMatchedWord V),
          ((χ.apply (c_e.apply z)).val ∈ L) ↔
            ∀ c' : Context V, (syntacticHom V L).toFunO c' = e' →
              (χ.apply (c'.apply z)).val ∉ L := by
      intro e' hne
      obtain ⟨c', hc'⟩ := (syntacticHom_surjective V L).2 e'
      have hnot : ¬ contextEquiv V L c_e c' := fun heq =>
        hne (hc'.symm.trans ((contextEquiv_iff_syntacticHom_eq.mp heq).symm.trans hce))
      rw [contextEquiv_iff] at hnot; push Not at hnot
      obtain ⟨χ, z, hχz⟩ := hnot
      simp only [Context.mul_apply] at hχz
      refine ⟨χ, z, ?_⟩
      have hiff : ∀ d : Context V, (syntacticHom V L).toFunO d = e' →
          ((χ.apply (d.apply z)).val ∈ L ↔ (χ.apply (c'.apply z)).val ∈ L) := fun d hd => by
        have := contextEquiv_iff_syntacticHom_eq.mpr (hd.trans hc'.symm) χ z
        simpa only [Context.mul_apply] using this
      constructor
      · intro h1 d hd; rw [hiff d hd]; tauto
      · intro h2; have := h2 c' hc'; tauto
    let S : Finset (syntacticExtAlgebra V L).O := Finset.univ.filter (· ≠ e)
    let A : (syntacticExtAlgebra V L).O → Language (Option α) := fun e' =>
      if hne : e' ≠ e then
        let χ := Classical.choose (hdist e' hne)
        let z := Classical.choose (Classical.choose_spec (hdist e' hne))
        let Lw : Language (Option α) :=
          { w | ∃ u v : List α,
              w = u.map some ++ [none] ++ v.map some ∧ χ.left ++ u ++ z.val ++ v ++ χ.right ∈ L }
        if (χ.apply (c_e.apply z)).val ∈ L then Lw else Lwᶜ
      else ⊤
    have hA_red : ∀ e' ∈ S, CDReduces Eopt Eα (A e') L := by
      intro e' he'
      have hne : e' ≠ e := (Finset.mem_filter.mp he').2
      dsimp only [A]; rw [dite_eq_left_of_eq_true (eq_true hne)]
      let χ := Classical.choose (hdist e' hne)
      let z := Classical.choose (Classical.choose_spec (hdist e' hne))
      by_cases hceL : (χ.apply (c_e.apply z)).val ∈ L
      · simp only [χ, z, hceL, ↓reduceIte]
        exact CDReduces.of_markedContextWrap Eopt Eα L _ _ _
      · simp only [χ, z, hceL, ↓reduceIte]
        exact (CDReduces.of_markedContextWrap Eopt Eα L _ _ _).compl
    have heq : langOfElem V L e = Lguard ⊓ ({ w | ∀ e' ∈ S, w ∈ A e' } : Language (Option α)) := by
      ext w
      change (∃ c : Context V, w = c.left.map some ++ [none] ++ c.right.map some ∧
          (syntacticHom V L).toFunO c = e) ↔
        w ∈ Lguard ∧ ∀ e' ∈ S, w ∈ A e'
      constructor
      · rintro ⟨c, rfl, hfc⟩
        refine ⟨⟨c.left, c.right, rfl, ?_, by simp; omega, ?_⟩, fun e' he' => ?_⟩
        · have hrel := contextEquiv_iff_syntacticHom_eq.mpr (hfc.trans hce.symm) χ_e w_e
          simp only [Context.mul_apply, Context.apply_val, List.append_assoc] at hrel
          have hacc' : χ_e.left ++ (c_e.left ++ (w_e.val ++ (c_e.right ++ χ_e.right))) ∈ L := by
            simpa [Context.apply_val, List.append_assoc] using hacc_L
          simpa [List.append_assoc] using hrel.mpr hacc'
        · have hsl : ((χ_e.left ++ c.left ++ w_e.val ++ c.right ++ χ_e.right).drop
              χ_e.left.length).take ((χ_e.left ++ c.left ++ w_e.val ++ c.right ++ χ_e.right).length
              - χ_e.left.length - χ_e.right.length) = (c.apply w_e).val := by
            have h1 : χ_e.left ++ c.left ++ w_e.val ++ c.right ++ χ_e.right =
                χ_e.left ++ (c.apply w_e).val ++ χ_e.right := by
              simp [Context.apply_val, List.append_assoc]
            rw [h1, List.append_assoc, List.drop_left, List.length_append, List.length_append,
              show χ_e.left.length + ((c.apply w_e).val.length + χ_e.right.length) -
                χ_e.left.length - χ_e.right.length = (c.apply w_e).val.length by omega,
              List.take_left]
          rw [hsl]; exact (c.apply w_e).prop
        · have hne : e' ≠ e := (Finset.mem_filter.mp he').2
          dsimp only [A]; rw [dite_eq_left_of_eq_true (eq_true hne)]
          let χ := Classical.choose (hdist e' hne)
          let z := Classical.choose (Classical.choose_spec (hdist e' hne))
          have hrel := contextEquiv_iff_syntacticHom_eq.mpr (hfc.trans hce.symm) χ z
          simp only [Context.mul_apply, Context.apply_val, List.append_assoc] at hrel
          by_cases hceL : (χ.apply (c_e.apply z)).val ∈ L
          · simp only [χ, z, hceL, ↓reduceIte]
            have hceL' : χ.left ++ (c_e.left ++ (z.val ++ (c_e.right ++ χ.right))) ∈ L := by
              simpa [Context.apply_val, List.append_assoc] using hceL
            exact ⟨c.left, c.right, rfl, by simpa [χ, z, List.append_assoc] using hrel.mpr hceL'⟩
          · simp only [χ, z, hceL, ↓reduceIte]
            rintro ⟨u, v, huv, hmem⟩
            obtain ⟨hu, hv⟩ := hsplit_eq huv; subst hu; subst hv
            have h1 := hrel.mp (by simpa [χ, z, List.append_assoc] using hmem)
            exact hceL (by simpa [Context.apply_val, List.append_assoc] using h1)
      · rintro ⟨hg, hall⟩
        obtain ⟨c, rfl⟩ := hguard_ctx w hg
        refine ⟨c, rfl, ?_⟩
        by_contra hne
        have he'_mem : (syntacticHom V L).toFunO c ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have hmem := hall _ he'_mem
        dsimp only [A] at hmem; rw [dite_eq_left_of_eq_true (eq_true hne)] at hmem
        let χ := Classical.choose (hdist _ hne)
        let z := Classical.choose (Classical.choose_spec (hdist _ hne))
        have hspec := Classical.choose_spec (Classical.choose_spec (hdist _ hne))
        by_cases hceL : (χ.apply (c_e.apply z)).val ∈ L
        · simp only [χ, z, hceL, ↓reduceIte] at hmem
          obtain ⟨u, v, huv, hLmem⟩ := hmem
          obtain ⟨hu, hv⟩ := hsplit_eq huv; subst hu; subst hv
          exact hspec.mp hceL c rfl
            (by simpa [χ, z, Context.apply_val, List.append_assoc] using hLmem)
        · simp only [χ, z, hceL, ↓reduceIte] at hmem
          apply hmem; refine ⟨c.left, c.right, rfl, ?_⟩
          by_contra hnotL; apply hceL
          exact hspec.mpr fun d hd hdL => hnotL (by
            have hrel := contextEquiv_iff_syntacticHom_eq.mpr hd χ z
            have hdL' : ((χ * d).apply z).val ∈ L := by simpa [χ, z, Context.mul_apply] using hdL
            simpa [χ, z, Context.mul_apply, Context.apply_val, List.append_assoc] using
              hrel.mp hdL')
    rw [heq]
    exact hguard_red.inter (CDReduces.biInter_finset S A L hA_red)
  · exact langOfElem_cdReduces_of_not_wls Eopt Eα hvpl hwls e

end Papers.arxiv_2302_13116
