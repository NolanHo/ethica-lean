/-
  Ethica
  ======
  Philosophy as Skeleton, Empirical & Formal Disciplines as Flesh (Lean 4).
-/

-- Volume 0: Foundational modal & meta-logical primitives
import Ethica.Core.Modal
import Ethica.Core.Audit
import Ethica.Epistemology.Basic
import Ethica.Ethics.Deontic

-- Historical proof modules referenced across Volumes I & II
import Ethica.Audits.Gettier
import Ethica.Audits.FitchParadox
import Ethica.Audits.MooreAndKK
import Ethica.Audits.HumeGuillotine
import Ethica.Audits.ChisholmParadox
import Ethica.Audits.ParfitRepugnant
import Ethica.Audits.KantianUniversal

-- Volume I: Epistemology -> Decision Science -> Game Theory
import Ethica.Epistemology.Dialectics
import Ethica.Epistemology.DecisionTheory
import Ethica.Epistemology.SocialEpistemology

-- Volume II: Meta-Ethics -> Consistent Families -> Social Choice Theory
import Ethica.MetaEthics.Structure
import Ethica.MetaEthics.Exclusions
import Ethica.MetaEthics.Systems
import Ethica.MetaEthics.SocialChoice

-- Volume III: System-Neutral Synthesis (Epistemic Responsibility)
import Ethica.Synthesis.EpistemicResponsibility
