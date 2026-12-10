{-# OPTIONS --safe --without-K #-}

-- Algebras
open import HeytingAlgebras

-- Upper-set structures
open import USet.Base
open import USet.Cover
open import USet.Localized
open import USet.Mon.CM.Cover
open import USet.Box.CKBox.Cover
open import USet.Lax.SL.Cover
open import USet.Lax.PLL.Cover
open import USet.Lax.PLL.Relational
open import USet.Lattice.Localized
open import USet.Positive.Localized

-- Boilerplate for proof systems/calculi
open import Context
open import Substitution

-- IPL ("Intuitionistic Propositional Logic")
open import Instances.IPL.System
open import Instances.IPL.Semantics.Interpretation
open import Instances.IPL.Semantics.Soundness
open import Instances.IPL.Semantics.Completeness
open import Instances.IPL.Semantics.NbE

-------------------------------
-- Constructive Modal Logics --
-------------------------------

-- CM ("Minimal constructive modal logic")
open import Instances.CM.System
open import Instances.CM.Semantics.Interpretation
open import Instances.CM.Semantics.Soundness
open import Instances.CM.Semantics.Completeness
open import Instances.CM.Semantics.NbE

-- CKBox ("Box-only Constructive K logic")
open import Instances.CKBox.System
open import Instances.CKBox.Semantics.Interpretation
open import Instances.CKBox.Semantics.Soundness
open import Instances.CKBox.Semantics.Completeness
open import Instances.CKBox.Semantics.NbE

-- CS4Box ("Box-only Constructive K logic")
open import Instances.CS4Box.System
open import Instances.CS4Box.Semantics.Interpretation
open import Instances.CS4Box.Semantics.Soundness
open import Instances.CS4Box.Semantics.Completeness
--open import Instances.CS4Box.Semantics.NbE

-- SL ("Minimal lax logic with axiom S")
open import Instances.SL.System
open import Instances.SL.Semantics.Interpretation
open import Instances.SL.Semantics.Soundness
open import Instances.SL.Semantics.Completeness
open import Instances.SL.Semantics.NbE

-- PLL ("Propositional Lax Logic")
open import Instances.PLL.System
open import Instances.PLL.Semantics.Interpretation
open import Instances.PLL.Semantics.Soundness
open import Instances.PLL.Semantics.Completeness
open import Instances.PLL.Semantics.NbE

-----------------------------
-- Non-Distributive Logics --
-----------------------------

-- LatLog ("Lattice Logic")
open import Instances.LatLog.System
open import Instances.LatLog.Semantics.Interpretation
open import Instances.LatLog.Semantics.Soundness
open import Instances.LatLog.Semantics.Completeness
open import Instances.LatLog.Semantics.NbE

-- LatLog.WeakLatLog ("Weak Lattice Logic")
open import Instances.LatLog.WeakLatLog.System
open import Instances.LatLog.WeakLatLog.Semantics.Interpretation
open import Instances.LatLog.WeakLatLog.Semantics.Soundness
open import Instances.LatLog.WeakLatLog.Semantics.Completeness

--------------------------
-- Programming examples --
--------------------------

open import Instances.Maybe
open import Instances.Err

-- Simply-typed program calculus (based on LatLog)
open import Instances.STPC.Calculus
open import Instances.STPC.Conversion
open import Instances.STPC.Completeness
open import Instances.STPC.Categorical.Semantics

-- STPC with a stronger equational theory
open import Instances.STPC.Strong.Conversion
open import Instances.STPC.Strong.Categorical.Semantics
