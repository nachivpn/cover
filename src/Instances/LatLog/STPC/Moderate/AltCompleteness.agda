-- Work-in-progress
{-# OPTIONS --safe #-}

module Instances.LatLog.STPC.Moderate.AltCompleteness where

open import Instances.LatLog.STPC.Calculus

open import Instances.LatLog.Semantics.Entailment
import Instances.LatLog.Semantics.Interpretation as Interpretation
import Instances.LatLog.Semantics.Soundness as Soundness

open import Function using (_∘_)
open import Data.Empty using (⊥ ; ⊥-elim)
open import Data.Unit using (⊤ ; tt)
open import Data.Sum using (_⊎_ ; inj₁ ; inj₂)
open import Data.Product
  using (Σ ; ∃ ; ∃₂ ; _,_ ; -,_ ; proj₁ ; proj₂ ; uncurry) renaming (_×_  to  _×′_) 
open import Relation.Binary.PropositionalEquality using (_≡_)
  renaming (refl to ≡-refl ; sym to ≡-sym ; trans to ≡-trans
  ; cong to ≡-cong ; cong₂ to ≡-cong₂ ; subst to ≡-subst)

open import Instances.LatLog.STPC.Moderate.Conversion

open import Family.Base Ctx
open import Family.CartesianClosure Ctx
open import Family.Cocartesian Ctx

-----------------------
-- Base cover system --
-----------------------

open import Family.InteractionSystem Ctx
open import Family.Monad Ctx

data ℙ : Ctx → Set where
  abort : Γ ⊢ 𝟘 → ℙ Γ
  match : Γ ⊢ (a ＋ b) → ℙ Γ

ℝ : ℙ Γ → Set
ℝ (abort t) = ⊥
ℝ (match t) = ⊤ ⊎ ⊤

𝕟 : (p : ℙ Γ) → ℝ p → Ctx
𝕟 (match {Γ} {a} {b} x) (inj₁ _) = [] `, a
𝕟 (match {Γ} {a} {b} x) (inj₂ _) = [] `, b

IS : IntStr
IS = record { ℙ = ℙ ; ℝ = ℝ ; 𝕟 = 𝕟 }

CS : CoverSystem
CS = IntCS IS

