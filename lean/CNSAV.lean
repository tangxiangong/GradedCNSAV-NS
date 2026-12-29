import CNSAV.TimeWeightedStep
import CNSAV.Solvability
import CNSAV.StartupLoss
import CNSAV.SAV
import CNSAV.ErrorEquation
import CNSAV.Front
import CNSAV.Tail
import CNSAV.DirectStokes
import CNSAV.DirectRate
import CNSAV.TimeWeightedEnergy
import CNSAV.WeightedIdentity
import CNSAV.DirectEnergy
import CNSAV.InitialEnergy
import CNSAV.StokesTransfer
import CNSAV.DiscreteInitial
import CNSAV.Continuation
import CNSAV.LocalLoad
import CNSAV.LocalAbsorption
import CNSAV.LocalStepBound
import CNSAV.LocalErrorClosure
import CNSAV.LocalErrorBudget
import CNSAV.PrefixComparison
import CNSAV.PaperData
import CNSAV.Startup
import CNSAV.PaperTheorem
import CNSAV.GradientBudget
import CNSAV.NodalStability
import CNSAV.NodalGradient
import CNSAV.ClippedEnergy
import CNSAV.RateData
import CNSAV.GradientLoad
import CNSAV.GradientRate
import CNSAV.LocalRates
import CNSAV.MeanConsistency
import CNSAV.MidpointConsistency
import CNSAV.StageError
import CNSAV.Grading
import CNSAV.GalerkinFlow

/-! Finite element time stepping for square-integrable solenoidal initial data.
WeightedTrajectory advances both the velocity and the exponential SAV. The
Oseen and CN intervals meet at the prescribed cutoff. The input estimates
in Paper.AnalyticInputs imply Paper.nonlinear_convergence and the
integrated stage bound. Paper.AnalyticInputs.highStep follows from
the spatial inequalities and joint energy. Paper.GradientInputs gives
the reference Stokes curve and its derivatives for the quadrature
estimate, together with the additional spatial product bounds.
StokesTransfer verifies the linear evolution comparison from the
stationary estimate and individual homogeneous smoothing bounds. -/
