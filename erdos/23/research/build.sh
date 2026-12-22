#!/bin/sh
set -e
clang++ -std=c++17 -fPIC -O3 -ffast-math -shared -undefined dynamic_lookup $(python -m pybind11 --includes) fg.cpp -o fg$(python-config --extension-suffix 2>/dev/null || python -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')
