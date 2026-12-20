import PareLean.Sha256
import PareLean.Report
import PareLean.Config
import PareLean.Discovery
import PareLean.Directives
import PareLean.Dag
import PareLean.Soundness
import PareLean.Cli

namespace PareLean
def version : String := PareLean.Cli.version
def specRef : String := PareLean.Cli.specRef
end PareLean
