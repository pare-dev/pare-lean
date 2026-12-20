.PHONY: build test test-scale dogfood check clean

LAKE ?= lake

build:
	$(LAKE) build

test: build
	$(LAKE) test

test-scale: build
	$(LAKE) exe test-scale

dogfood: build
	$(LAKE) exe pare-lean check --fail-on-warn

check: build test dogfood

clean:
	$(LAKE) clean
