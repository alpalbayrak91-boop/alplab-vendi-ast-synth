/-
SPDX-License-Identifier: MIT
Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true -Dlinter.all=true`) formal soundness
proofs for v7.3.0 five-surface SemVer monotonicity and release-asset manifest verification.
Zero external axioms, zero classical choice, and zero native/kernel numeric evaluation shortcuts.
-/

namespace Konu4V730SemverManifestParitySoundness

/-- Strict semantic version triple `(major, minor, patch)`. -/
structure SemVer where
  /-- Major version component. -/
  major : Nat
  /-- Minor version component. -/
  minor : Nat
  /-- Patch version component. -/
  patch : Nat

/-- Lexicographic order `a <= b` on semantic version triples. -/
def semverLe (a b : SemVer) : Prop :=
  a.major < b.major ∨
    (a.major = b.major ∧ (a.minor < b.minor ∨ (a.minor = b.minor ∧ a.patch ≤ b.patch)))

/-- Strict lexicographic order `a < b` on semantic version triples. -/
def semverLt (a b : SemVer) : Prop :=
  a.major < b.major ∨
    (a.major = b.major ∧ (a.minor < b.minor ∨ (a.minor = b.minor ∧ a.patch < b.patch)))

/-- Five version-bearing metadata surfaces in `alplab-vendi-ast-synth`. -/
structure ReleaseSurfaces where
  /-- Version declared in `pyproject.toml`. -/
  pyprojectToml : SemVer
  /-- Version declared in `src/alplab_vendi_ast_synth/__init__.py`. -/
  packageInit : SemVer
  /-- Version declared in `CITATION.cff`. -/
  citationCff : SemVer
  /-- Version declared in `.zenodo.json`. -/
  zenodoJson : SemVer
  /-- Version declared in `README.md` top header. -/
  readmeHeader : SemVer

/-- Pairwise lock condition checked by the five-surface release auditor. -/
def pairwiseLocked (s : ReleaseSurfaces) : Prop :=
  s.pyprojectToml = s.packageInit ∧
    s.packageInit = s.citationCff ∧
      s.citationCff = s.zenodoJson ∧
        s.zenodoJson = s.readmeHeader

/-- Three-way `v600` metadata parity (`pyproject.toml == CITATION.cff == .zenodo.json`). -/
def v600ThreeWayParity (s : ReleaseSurfaces) : Prop :=
  s.pyprojectToml = s.citationCff ∧ s.citationCff = s.zenodoJson

/-- A single release asset entry pairing expected manifest digest/size with live blob digest/size. -/
structure AssetCheck where
  /-- Expected SHA-256 digest recorded in the release manifest. -/
  expectedDigest : Nat
  /-- Actual SHA-256 digest computed from the repository tree blob. -/
  actualDigest : Nat
  /-- Expected byte length recorded in the release manifest. -/
  expectedBytes : Nat
  /-- Actual byte length of the repository tree blob. -/
  actualBytes : Nat

/-- Validity predicate for a single release asset check. -/
def assetValid (a : AssetCheck) : Prop :=
  a.actualDigest = a.expectedDigest ∧ a.actualBytes = a.expectedBytes

/-- Validity predicate for an entire release manifest of asset checks. -/
def manifestValid : List AssetCheck → Prop
  | [] => True
  | a :: rest => assetValid a ∧ manifestValid rest

/-- Theorem 1: Reflexivity of `semverLe`. -/
theorem t01_semverLe_refl (v : SemVer) : semverLe v v :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, Nat.le_refl v.patch⟩⟩

/-- Theorem 2: Strict `semverLt` implies non-strict `semverLe`. -/
theorem t02_semverLt_imp_semverLe {a b : SemVer} (h : semverLt a b) : semverLe a b :=
  match h with
  | Or.inl hmaj => Or.inl hmaj
  | Or.inr ⟨hmajEq, Or.inl hmin⟩ => Or.inr ⟨hmajEq, Or.inl hmin⟩
  | Or.inr ⟨hmajEq, Or.inr ⟨hminEq, hpat⟩⟩ =>
      Or.inr ⟨hmajEq, Or.inr ⟨hminEq, Nat.le_of_lt hpat⟩⟩

/-- Theorem 3: Strict `semverLt a b` implies `a ≠ b` (legacy exact-equality lock rejects upgrades). -/
theorem t03_semverLt_ne {a b : SemVer} (h : semverLt a b) : a ≠ b := by
  intro heq
  subst heq
  cases h with
  | inl hmaj => exact Nat.lt_irrefl a.major hmaj
  | inr hrest =>
      cases hrest.2 with
      | inl hmin => exact Nat.lt_irrefl a.minor hmin
      | inr hpat => exact Nat.lt_irrefl a.patch hpat.2

/-- Theorem 4: Upgrading minor component `m < m'` yields `semverLt` under identical major version. -/
theorem t04_minor_upgrade_strict (maj m m' p p' : Nat) (hm : m < m') :
    semverLt ⟨maj, m, p⟩ ⟨maj, m', p'⟩ :=
  Or.inr ⟨rfl, Or.inl hm⟩

/-- Theorem 5: Minor upgrade is accepted by the monotone floor gate `semverLe` yet rejected by `=`. -/
theorem t05_minor_upgrade_monotone_accepts_and_eq_rejects
    (maj m m' p p' : Nat) (hm : m < m') :
    semverLe ⟨maj, m, p⟩ ⟨maj, m', p'⟩ ∧ ⟨maj, m, p⟩ ≠ (⟨maj, m', p'⟩ : SemVer) :=
  let hlt := t04_minor_upgrade_strict maj m m' p p' hm
  ⟨t02_semverLt_imp_semverLe hlt, t03_semverLt_ne hlt⟩

/-- Theorem 6: Antisymmetry of `semverLe`. -/
theorem t06_semverLe_antisymm {a b : SemVer}
    (hab : semverLe a b) (hba : semverLe b a) : a = b := by
  cases a with
  | mk majA minA patA =>
    cases b with
    | mk majB minB patB =>
      cases hab with
      | inl hmajAB =>
        cases hba with
        | inl hmajBA => exact False.elim (Nat.lt_irrefl majA (Nat.lt_trans hmajAB hmajBA))
        | inr hrestBA =>
          have hEq : majB = majA := hrestBA.1
          exact False.elim (Nat.lt_irrefl majA (hEq ▸ hmajAB))
      | inr hrestAB =>
        have hmajEq : majA = majB := hrestAB.1
        cases hba with
        | inl hmajBA =>
          exact False.elim (Nat.lt_irrefl majA (hmajEq ▸ hmajBA))
        | inr hrestBA =>
          cases hrestAB.2 with
          | inl hminAB =>
            cases hrestBA.2 with
            | inl hminBA => exact False.elim (Nat.lt_irrefl minA (Nat.lt_trans hminAB hminBA))
            | inr hminEqBA =>
              have hEqMin : minB = minA := hminEqBA.1
              exact False.elim (Nat.lt_irrefl minA (hEqMin ▸ hminAB))
          | inr hpatAB =>
            have hminEq : minA = minB := hpatAB.1
            cases hrestBA.2 with
            | inl hminBA =>
              exact False.elim (Nat.lt_irrefl minA (hminEq ▸ hminBA))
            | inr hpatBA =>
              have hpatEq : patA = patB := Nat.le_antisymm hpatAB.2 hpatBA.2
              cases hmajEq
              cases hminEq
              cases hpatEq
              rfl

/-- Theorem 7: Transitivity of `semverLe`. -/
theorem t07_semverLe_trans {a b c : SemVer}
    (hab : semverLe a b) (hbc : semverLe b c) : semverLe a c := by
  cases hab with
  | inl hmajAB =>
    cases hbc with
    | inl hmajBC => exact Or.inl (Nat.lt_trans hmajAB hmajBC)
    | inr hrestBC => exact Or.inl (hrestBC.1 ▸ hmajAB)
  | inr hrestAB =>
    cases hbc with
    | inl hmajBC => exact Or.inl (hrestAB.1.symm ▸ hmajBC)
    | inr hrestBC =>
      have hmajAC : a.major = c.major := Eq.trans hrestAB.1 hrestBC.1
      cases hrestAB.2 with
      | inl hminAB =>
        cases hrestBC.2 with
        | inl hminBC => exact Or.inr ⟨hmajAC, Or.inl (Nat.lt_trans hminAB hminBC)⟩
        | inr hpatBC => exact Or.inr ⟨hmajAC, Or.inl (hpatBC.1 ▸ hminAB)⟩
      | inr hpatAB =>
        cases hrestBC.2 with
        | inl hminBC => exact Or.inr ⟨hmajAC, Or.inl (hpatAB.1.symm ▸ hminBC)⟩
        | inr hpatBC =>
          exact Or.inr ⟨hmajAC, Or.inr ⟨Eq.trans hpatAB.1 hpatBC.1, Nat.le_trans hpatAB.2 hpatBC.2⟩⟩

/-- Theorem 8: Five-surface pairwise lock implies `v600` three-way citation/zenodo parity. -/
theorem t08_pairwiseLocked_imp_v600ThreeWayParity {s : ReleaseSurfaces}
    (h : pairwiseLocked s) : v600ThreeWayParity s :=
  ⟨Eq.trans h.1 h.2.1, h.2.2.1⟩

/-- Theorem 9: Five-surface pairwise lock implies `pyproject.toml == README.md` header parity. -/
theorem t09_pairwiseLocked_imp_pyproject_eq_readme {s : ReleaseSurfaces}
    (h : pairwiseLocked s) : s.pyprojectToml = s.readmeHeader :=
  Eq.trans h.1 (Eq.trans h.2.1 (Eq.trans h.2.2.1 h.2.2.2))

/-- Theorem 10: Five-surface lock plus monotone floor transfers floor satisfaction to all surfaces. -/
theorem t10_pairwiseLocked_transfers_floor {s : ReleaseSurfaces} {floor : SemVer}
    (hlock : pairwiseLocked s) (hfloor : semverLe floor s.pyprojectToml) :
    semverLe floor s.packageInit ∧
      semverLe floor s.citationCff ∧
        semverLe floor s.zenodoJson ∧
          semverLe floor s.readmeHeader := by
  have h1 : s.pyprojectToml = s.packageInit := hlock.1
  have h2 : s.pyprojectToml = s.citationCff := Eq.trans h1 hlock.2.1
  have h3 : s.pyprojectToml = s.zenodoJson := Eq.trans h2 hlock.2.2.1
  have h4 : s.pyprojectToml = s.readmeHeader := Eq.trans h3 hlock.2.2.2
  exact ⟨h1 ▸ hfloor, h2 ▸ hfloor, h3 ▸ hfloor, h4 ▸ hfloor⟩

/-- Theorem 11: Manifest validity distributes over list concatenation. -/
theorem t11_manifestValid_append (xs ys : List AssetCheck) :
    manifestValid (xs ++ ys) ↔ (manifestValid xs ∧ manifestValid ys) := by
  induction xs with
  | nil =>
    constructor
    · intro h; exact ⟨trivial, h⟩
    · intro h; exact h.2
  | cons a rest ih =>
    constructor
    · intro h
      exact ⟨⟨h.1, (ih.mp h.2).1⟩, (ih.mp h.2).2⟩
    · intro h
      exact ⟨h.1.1, ih.mpr ⟨h.1.2, h.2⟩⟩

/-- Theorem 12: Any single digest mismatch anywhere in the manifest forces `¬ manifestValid`. -/
theorem t12_tampered_digest_rejects_manifest
    (prefixList suffixList : List AssetCheck) (bad : AssetCheck)
    (htamper : bad.actualDigest ≠ bad.expectedDigest) :
    ¬ manifestValid (prefixList ++ bad :: suffixList) := by
  intro hvalid
  have htail : manifestValid (bad :: suffixList) :=
    ((t11_manifestValid_append prefixList (bad :: suffixList)).mp hvalid).2
  exact htamper htail.1.1

#print axioms t01_semverLe_refl
#print axioms t02_semverLt_imp_semverLe
#print axioms t03_semverLt_ne
#print axioms t04_minor_upgrade_strict
#print axioms t05_minor_upgrade_monotone_accepts_and_eq_rejects
#print axioms t06_semverLe_antisymm
#print axioms t07_semverLe_trans
#print axioms t08_pairwiseLocked_imp_v600ThreeWayParity
#print axioms t09_pairwiseLocked_imp_pyproject_eq_readme
#print axioms t10_pairwiseLocked_transfers_floor
#print axioms t11_manifestValid_append
#print axioms t12_tampered_digest_rejects_manifest

end Konu4V730SemverManifestParitySoundness
