"""plasTeX package for the web version of the blueprint: equation numbers.

The paper (amsart) numbers equations consecutively; plasTeX departs from this
in three ways, corrected here (the pdf version needs only
\\counterwithout{equation}{chapter}, see print.tex).

* The report class resets the equation counter at every chapter, and the
  paper's sections are the chapters of the blueprint: the reset is removed.
* plasTeX's `split` and `cases` are numbered arrays whose rows step the
  equation counter; in LaTeX they only structure the enclosing display, so they
  are made unnumbered.
* plasTeX's `multline` steps the counter at every row; in LaTeX it is one
  numbered equation, so it is defined as such.
"""

from plasTeX.Base.LaTeX.Math import equation
from plasTeX.Packages.amsmath import _AMSEquationStar


class split(_AMSEquationStar):
    macroName = 'split'


class cases(_AMSEquationStar):
    macroName = 'cases'


class multline(equation):
    macroName = 'multline'


def ProcessOptions(options, document):
    document.context.counters['equation'].resetby = None
